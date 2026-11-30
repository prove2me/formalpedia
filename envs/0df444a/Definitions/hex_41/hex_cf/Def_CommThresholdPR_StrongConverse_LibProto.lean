-- Prove2me | Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
-- name    : CommThresholdPR_StrongConverse_LibProto
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:28:18.594069+00:00
-- url     : https://prove2.me/theorems/41cfa1c9-b472-4e4b-8250-d542105c17e9
-- title:
--   Binary-protocol law library (Exact Communication Threshold)
-- statement:
--   A support library on the binary-protocol model of the *Exact Communication Threshold* development, built on `Def_CommThresholdPR_StrongConverse_LibCore`.
--
--   For a private-coin tree $t$ it defines the joint law of inputs, outputs and padded transcript on an input law $\mu$, and the internal information $I(X;T\mid Y)+I(Y;T\mid X)$ of the tree. It proves that the information cost and error of a protocol with public randomness $R$ are the $R$-averages of the corresponding tree quantities, that $\operatorname{IC}_\mu(\pi)=I(X;V\mid Y)+I(Y;V\mid X)$ for the full history $V=(R,T)$, the input marginal of a protocol law is $\mu$, and the formulas for public mixtures and finite public alphabets. It characterizes zero-cost protocols (only leaves at reachable seeds), shows they have zero information and error at least $1-\omega(g,\mu)$, that the zero-message value is attained by deterministic maps, and computes laws, information and error of deterministic decision trees.
--
--   Source: Suruga, *The Exact Communication Threshold for Parallel Repetition*, §2.1–2.2, §7.1–7.2.
-- source:
--   Suruga, STOC 2027 submission #304, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/304.pdf, §2.1–2.2, §7.1–7.2

import Definitions.hex_e9.hex_c9.Def_CommThresholdPR_StrongConverse_LibCore

/-!
# CT.Proto — protocol laws, slices over public randomness, zero-cost protocols

Interface module (owner: fork PROTO).
-/

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CommThresholdPR.StrongConverse

namespace BinaryTree
variable {X Y A B : Type}

/-- The law of a private-coin tree on input law `μ`, with its padded transcript. -/
def law (t : BinaryTree X Y A B) (μ : PMF (X × Y)) : PMF (Record X Y A B t.Trace) :=
  μ.bind fun xy => (t.finiteRun xy.1 xy.2).map fun z => ⟨xy.1, xy.2, z.2.1, z.2.2, z.1⟩

/-- Internal information of a private-coin tree. -/
def info [Fintype X] [Fintype Y] (t : BinaryTree X Y A B) (μ : PMF (X × Y)) : ℝ :=
  cmi (t.law μ) Record.x Record.v Record.y + cmi (t.law μ) Record.y Record.v Record.x

end BinaryTree

namespace DecisionTree
variable {X Y A B : Type}

/-- Padded transcript of a deterministic tree. -/
def pad (t : DecisionTree X Y A B) (x : X) (y : Y) : t.randomize.Trace :=
  fun i => (t.run x y).1[i.val]?

end DecisionTree


/-! ## Generic PMF helpers (fork PROTO) -/
section ProtoHelpers

theorem proto_prob_eq_apply {Ω : Type} [Fintype Ω] (p : PMF Ω) (a : Ω) :
    prob p (fun ω => ω = a) = (p a).toReal := by
  classical
  rw [prob_def]; simp

theorem proto_pmf_ext_toReal {Ω : Type} {p q : PMF Ω} (h : ∀ a, (p a).toReal = (q a).toReal) :
    p = q := by
  ext a; exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (PMF.apply_ne_top q a)).1 (h a)

/-- Probability of an event that is determined (on supports) by the mixing index. -/
theorem proto_prob_bind_det {I Ω W : Type} [Fintype I] [Fintype Ω] (J : PMF I)
    (K : I → PMF Ω) (h : Ω → W) (f : I → W)
    (hfg : ∀ i ∈ J.support, ∀ ω ∈ (K i).support, h ω = f i) (E : W → Prop) :
    prob (J.bind K) (fun ω => E (h ω)) = prob J (fun i => E (f i)) := by
  classical
  rw [prob_bind, prob_def J]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : J i = 0
  · simp [hi]
  · have hiS : i ∈ J.support := (PMF.mem_support_iff _ _).2 hi
    by_cases hE : E (f i)
    · rw [if_pos hE, prob_eq_one_of_forall, mul_one]
      intro ω hω; rw [hfg i hiS ω hω]; exact hE
    · rw [if_neg hE, prob_eq_zero_of_forall, mul_zero]
      intro ω hω; rw [hfg i hiS ω hω]; exact hE

/-- Conditioning a mixture on an event determined by the mixing index. -/
theorem proto_condition_bind_det {I Ω W : Type} [Fintype I] [Fintype Ω] (J : PMF I)
    (K : I → PMF Ω) (h : Ω → W) (f : I → W)
    (hfg : ∀ i ∈ J.support, ∀ ω ∈ (K i).support, h ω = f i) (c : W)
    (hc : 0 < prob J (fun i => f i = c)) :
    condition (J.bind K) (fun ω => h ω = c) = (condition J (fun i => f i = c)).bind K := by
  classical
  have hP : prob (J.bind K) (fun ω => h ω = c) = prob J (fun i => f i = c) :=
    proto_prob_bind_det J K h f hfg (fun w => w = c)
  apply proto_pmf_ext_toReal
  intro ω
  rw [condition_apply_toReal _ _ (by rw [hP]; exact hc), bind_apply_toReal, bind_apply_toReal, hP]
  simp_rw [condition_apply_toReal J _ hc]
  split_ifs with hω
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hJK : (J i).toReal * (K i ω).toReal = 0
    · rcases mul_eq_zero.1 hJK with h1 | h1 <;> simp [h1]
    · have hi : J i ≠ 0 := by intro h0; apply hJK; simp [h0]
      have hk : K i ω ≠ 0 := by intro h0; apply hJK; simp [h0]
      have := hfg i ((PMF.mem_support_iff _ _).2 hi) ω ((PMF.mem_support_iff _ _).2 hk)
      rw [if_pos (this ▸ hω)]; ring
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hfi
    · by_cases hk : K i ω = 0
      · simp [hk]
      · by_cases hi : J i = 0
        · simp [hi]
        · exact absurd ((hfg i ((PMF.mem_support_iff _ _).2 hi) ω
            ((PMF.mem_support_iff _ _).2 hk)).trans hfi) hω
    · simp

end ProtoHelpers

section Laws
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Embedding of a tree record into the protocol history at public seed `r`. -/
def Protocol.embed (π : Protocol X Y A B) (r : Fin π.publicSize) :
    Record X Y A B (π.tree r).Trace → Record X Y A B π.History :=
  fun z => ⟨z.x, z.y, z.a, z.b, ⟨r, z.v⟩⟩

theorem law_eq_bind (π : Protocol X Y A B) (μ : PMF (X × Y)) :
    π.law μ = π.publicLaw.bind (fun r => ((π.tree r).law μ).map (π.embed r)) := by
  unfold Protocol.law BinaryTree.law
  simp_rw [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  rfl

theorem proto_embed_support (π : Protocol X Y A B) (μ : PMF (X × Y)) :
    ∀ r ∈ π.publicLaw.support, ∀ z ∈ (((π.tree r).law μ).map (π.embed r)).support, z.v.1 = r := by
  intro r _ z hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨w, _, rfl⟩ := hz
  rfl

theorem law_condition_public' (π : Protocol X Y A B) (μ : PMF (X × Y)) (r : Fin π.publicSize)
    (hr : π.publicLaw r ≠ 0) :
    condition (π.law μ) (fun z => z.v.1 = r) = ((π.tree r).law μ).map (π.embed r) := by
  classical
  have hpos : 0 < prob π.publicLaw (fun i => i = r) := by
    rw [proto_prob_eq_apply]; exact ENNReal.toReal_pos hr (PMF.apply_ne_top _ _)
  have key := proto_condition_bind_det π.publicLaw (fun r => ((π.tree r).law μ).map (π.embed r))
    (fun z => z.v.1) id (proto_embed_support π μ) r (by simpa using hpos)
  rw [law_eq_bind]
  refine key.trans ?_
  have hc : condition π.publicLaw (fun i => id i = r) = PMF.pure r := by
    apply proto_pmf_ext_toReal; intro i
    rw [condition_apply_toReal _ _ (by simpa using hpos)]
    simp only [id]
    rw [proto_prob_eq_apply]
    by_cases h : i = r
    · subst h; simp [PMF.pure_apply, div_self (ENNReal.toReal_pos hr (PMF.apply_ne_top _ _)).ne']
    · simp [h, PMF.pure_apply]
  rw [hc, PMF.pure_bind]

theorem tree_law_map_xy (t : BinaryTree X Y A B) (μ : PMF (X × Y)) :
    (t.law μ).map (fun z => (z.x, z.y)) = μ := by
  unfold BinaryTree.law
  rw [PMF.map_bind]
  simp_rw [PMF.map_comp]
  have : ∀ xy : X × Y, ((t.finiteRun xy.1 xy.2).map ((fun z : Record X Y A B t.Trace => (z.x, z.y)) ∘
      fun z => (⟨xy.1, xy.2, z.2.1, z.2.2, z.1⟩ : Record X Y A B t.Trace))) = PMF.pure xy := by
    intro xy; exact PMF.map_const (p := t.finiteRun xy.1 xy.2) xy
  simp_rw [this]; exact PMF.bind_pure _

theorem law_map_xy (π : Protocol X Y A B) (μ : PMF (X × Y)) :
    (π.law μ).map (fun z => (z.x, z.y)) = μ := by
  rw [law_eq_bind, PMF.map_bind]
  simp_rw [PMF.map_comp]
  have : ∀ r, ((π.tree r).law μ).map ((fun z : Record X Y A B π.History => (z.x, z.y)) ∘ π.embed r)
      = μ := fun r => tree_law_map_xy (π.tree r) μ
  simp_rw [this]; exact PMF.bind_const _ _

/-- Conditioning the protocol law on its public seed gives the tree law. -/
theorem law_condition_public (π : Protocol X Y A B) (μ : PMF (X × Y)) (r : Fin π.publicSize)
    (hr : π.publicLaw r ≠ 0) :
    (condition (π.law μ) (fun z => z.v.1 = r)).map
        (fun z => (z.x, z.y, z.a, z.b)) =
      ((π.tree r).law μ).map (fun z => (z.x, z.y, z.a, z.b)) := by
  rw [law_condition_public' π μ r hr, PMF.map_comp]; rfl

theorem prob_public (π : Protocol X Y A B) (μ : PMF (X × Y)) (r : Fin π.publicSize) :
    prob (π.law μ) (fun z => z.v.1 = r) = (π.publicLaw r).toReal := by
  have key := proto_prob_bind_det π.publicLaw (fun r => ((π.tree r).law μ).map (π.embed r))
    (fun z => z.v.1) id (proto_embed_support π μ) (fun i => i = r)
  rw [law_eq_bind]
  exact key.trans (proto_prob_eq_apply _ _)

theorem info_nonneg (π : Protocol X Y A B) (μ : PMF (X × Y)) : 0 ≤ π.info μ :=
  add_nonneg (cmi_nonneg _ _ _ _) (cmi_nonneg _ _ _ _)

theorem tree_info_nonneg (t : BinaryTree X Y A B) (μ : PMF (X × Y)) : 0 ≤ t.info μ :=
  add_nonneg (cmi_nonneg _ _ _ _) (cmi_nonneg _ _ _ _)

/-- Mapping a tree law into the protocol history does not change information
terms whose outer variables are functions of the inputs. -/
theorem proto_cmi_embed {α γ : Type} [Fintype α] [Fintype γ] (π : Protocol X Y A B)
    (μ : PMF (X × Y)) (r : Fin π.publicSize) (f : X → Y → α) (h : X → Y → γ) :
    cmi (((π.tree r).law μ).map (π.embed r)) (fun z => f z.x z.y) Record.v (fun z => h z.x z.y) =
      cmi ((π.tree r).law μ) (fun z => f z.x z.y) Record.v (fun z => h z.x z.y) := by
  classical
  rw [cmi_map]
  exact cmi_congr_ae _ _ _ _ _ _ _ id id (fun τ => (⟨r, τ⟩ : π.History))
    (fun hh => if h1 : hh.1 = r then h1 ▸ hh.2 else fun _ => none) id id
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by simp [Protocol.embed])
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Information cost is the public average of the tree informations. -/
theorem info_eq_sum (π : Protocol X Y A B) (μ : PMF (X × Y)) :
    π.info μ = ∑ r, (π.publicLaw r).toReal * (π.tree r).info μ := by
  have e1 := cmi_eq_sum (π.law μ) Record.x Record.v Record.y (fun z => z.v.1)
  have e2 := cmi_eq_sum (π.law μ) Record.y Record.v Record.x (fun z => z.v.1)
  show cmi (π.law μ) Record.x Record.v (fun z => (z.y, z.v.1)) +
    cmi (π.law μ) Record.y Record.v (fun z => (z.x, z.v.1)) = _
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [prob_public]
  by_cases hr : π.publicLaw r = 0
  · simp [hr]
  · rw [law_condition_public' π μ r hr, ← mul_add]
    congr 1
    exact congrArg₂ (· + ·) (proto_cmi_embed π μ r (fun x _ => x) (fun _ y => y))
      (proto_cmi_embed π μ r (fun _ y => y) (fun x _ => x))

theorem proto_prob_law_xy (π : Protocol X Y A B) (μ : PMF (X × Y)) (P : X → Y → Prop) :
    prob (π.law μ) (fun z => P z.x z.y) = prob μ (fun xy => P xy.1 xy.2) := by
  conv_rhs => rw [← law_map_xy π μ]
  rw [prob_map]

theorem proto_prob_tree_law_xy (t : BinaryTree X Y A B) (μ : PMF (X × Y)) (P : X → Y → Prop) :
    prob (t.law μ) (fun z => P z.x z.y) = prob μ (fun xy => P xy.1 xy.2) := by
  conv_rhs => rw [← tree_law_map_xy t μ]
  rw [prob_map]

theorem proto_prob_law_xy_pub (π : Protocol X Y A B) (μ : PMF (X × Y)) (P : X → Y → Prop)
    (c : Fin π.publicSize) :
    prob (π.law μ) (fun z => P z.x z.y ∧ z.v.1 = c) =
      (π.publicLaw c).toReal * prob μ (fun xy => P xy.1 xy.2) := by
  classical
  rw [law_eq_bind, prob_bind]
  simp_rw [prob_map]
  rw [Finset.sum_eq_single c]
  · congr 1
    rw [← proto_prob_tree_law_xy (π.tree c) μ P]
    exact prob_congr _ (fun z _ => by simp [Protocol.embed])
  · intro b _ hb
    rw [prob_eq_zero_of_forall, mul_zero]
    intro z _ h; exact hb h.2
  · simp

/-- Information cost equals the plain sum `I(X;V|Y) + I(Y;V|X)` (public seed is
independent of the inputs and is part of `V`). -/
theorem info_eq_infoSum (π : Protocol X Y A B) (μ : PMF (X × Y)) :
    π.info μ = infoSum (π.law μ) := by
  classical
  have key : ∀ {α γ : Type} [Fintype α] [Fintype γ] (f : X → Y → α) (h : X → Y → γ),
      cmi (π.law μ) (fun z => f z.x z.y) Record.v (fun z => h z.x z.y) =
      cmi (π.law μ) (fun z => f z.x z.y) Record.v (fun z => (h z.x z.y, z.v.1)) := by
    intro α γ _ _ f h
    have hc := cmi_chain (π.law μ) (fun z => f z.x z.y) (fun z => z.v.1) Record.v
      (fun z => h z.x z.y)
    have h1 : cmi (π.law μ) (fun z => f z.x z.y) (fun z => (z.v.1, z.v)) (fun z => h z.x z.y) =
        cmi (π.law μ) (fun z => f z.x z.y) Record.v (fun z => h z.x z.y) :=
      cmi_congr_ae _ _ _ _ _ _ _ id id (fun hh => (hh.1, hh)) Prod.snd id id
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl)
    have h0 : cmi (π.law μ) (fun z => f z.x z.y) (fun z => z.v.1) (fun z => h z.x z.y) = 0 := by
      apply cmi_eq_zero_of_condIndep
      intro a b c
      have e1 : prob (π.law μ) (fun z => f z.x z.y = a ∧ z.v.1 = b ∧ h z.x z.y = c) =
          (π.publicLaw b).toReal * prob μ (fun xy => f xy.1 xy.2 = a ∧ h xy.1 xy.2 = c) := by
        rw [← proto_prob_law_xy_pub π μ (fun x y => f x y = a ∧ h x y = c) b]
        exact prob_congr _ (fun z _ => by tauto)
      have e2 : prob (π.law μ) (fun z => z.v.1 = b ∧ h z.x z.y = c) =
          (π.publicLaw b).toReal * prob μ (fun xy => h xy.1 xy.2 = c) := by
        rw [← proto_prob_law_xy_pub π μ (fun x y => h x y = c) b]
        exact prob_congr _ (fun z _ => by tauto)
      rw [e1, e2, proto_prob_law_xy π μ (fun x y => h x y = c),
        proto_prob_law_xy π μ (fun x y => f x y = a ∧ h x y = c)]
      ring
    rw [← h1, hc, h0, zero_add]
  unfold infoSum
  show cmi (π.law μ) Record.x Record.v (fun z => (z.y, z.v.1)) +
    cmi (π.law μ) Record.y Record.v (fun z => (z.x, z.v.1)) = _
  rw [← key (fun x _ => x) (fun _ y => y), ← key (fun _ y => y) (fun x _ => x)]

theorem protocolError_eq_sum (g : TotalRelation X Y A B) (π : Protocol X Y A B)
    (μ : PMF (X × Y)) :
    protocolError g μ π = ∑ r, (π.publicLaw r).toReal * lawError g ((π.tree r).law μ) := by
  unfold protocolError lawError
  rw [law_eq_bind, prob_bind]
  simp_rw [prob_map]
  rfl

theorem protocolError_nonneg (g : TotalRelation X Y A B) (π : Protocol X Y A B)
    (μ : PMF (X × Y)) : 0 ≤ protocolError g μ π := prob_nonneg _ _

theorem protocolError_le_one (g : TotalRelation X Y A B) (π : Protocol X Y A B)
    (μ : PMF (X × Y)) : protocolError g μ π ≤ 1 := prob_le_one _ _

theorem proto_map_inj_apply {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f)
    (a : α) : p.map f (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; rw [if_neg]; intro h; exact hb (hf h).symm

theorem proto_map_apply_of_not_mem {α β : Type} (p : PMF α) (f : α → β) (b : β)
    (hb : ∀ a, f a ≠ b) : p.map f b = 0 := by
  rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun a => if_neg (fun h => hb a h.symm)

theorem proto_withPublic_sum {U : Type} [Fintype U] (p : PMF U) (t : U → BinaryTree X Y A B)
    (F : BinaryTree X Y A B → ℝ) :
    ∑ r, ((Protocol.withPublic p t).publicLaw r).toReal * F ((Protocol.withPublic p t).tree r) =
      ∑ u, (p u).toReal * F (t u) := by
  classical
  refine Fintype.sum_equiv (Fintype.equivFin U).symm _ _ (fun r => ?_)
  show ((p.map (Fintype.equivFin U)) r).toReal * F (t ((Fintype.equivFin U).symm r)) = _
  congr 2
  conv_lhs => rw [← (Fintype.equivFin U).apply_symm_apply r]
  exact proto_map_inj_apply _ _ (Fintype.equivFin U).injective _

theorem withPublic_info {U : Type} [Fintype U] (p : PMF U) (t : U → BinaryTree X Y A B)
    (μ : PMF (X × Y)) :
    (Protocol.withPublic p t).info μ = ∑ u, (p u).toReal * (t u).info μ := by
  rw [info_eq_sum]; exact proto_withPublic_sum p t (fun s => s.info μ)

theorem withPublic_error {U : Type} [Fintype U] (g : TotalRelation X Y A B) (p : PMF U)
    (t : U → BinaryTree X Y A B) (μ : PMF (X × Y)) :
    protocolError g μ (Protocol.withPublic p t) =
      ∑ u, (p u).toReal * lawError g ((t u).law μ) := by
  rw [protocolError_eq_sum]; exact proto_withPublic_sum p t (fun s => lawError g (s.law μ))

set_option linter.deprecated false in
theorem proto_publicMix_sum (π σ : Protocol X Y A B) (α : NNReal) (hα : α ≤ 1)
    (F : BinaryTree X Y A B → ℝ) :
    ∑ r, ((publicMix π σ α hα).publicLaw r).toReal * F ((publicMix π σ α hα).tree r) =
      (α : ℝ) * ∑ r, (π.publicLaw r).toReal * F (π.tree r) +
      (1 - (α : ℝ)) * ∑ r, (σ.publicLaw r).toReal * F (σ.tree r) := by
  classical
  unfold publicMix
  rw [proto_withPublic_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [bind_apply_toReal, Fintype.sum_bool]
    simp only [PMF.bernoulli_apply, cond_true, cond_false, if_true, Bool.false_eq_true, if_false]
    rw [proto_map_inj_apply _ _ Sum.inl_injective,
      proto_map_apply_of_not_mem _ _ _ (fun a => Sum.inr_ne_inl)]
    simp; ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [bind_apply_toReal, Fintype.sum_bool]
    simp only [PMF.bernoulli_apply, cond_true, cond_false, if_true, Bool.false_eq_true, if_false]
    rw [proto_map_inj_apply _ _ Sum.inr_injective,
      proto_map_apply_of_not_mem _ _ _ (fun a => Sum.inl_ne_inr)]
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hα]
    simp; ring

theorem publicMix_info (π σ : Protocol X Y A B) (α : NNReal) (hα : α ≤ 1) (μ : PMF (X × Y)) :
    (publicMix π σ α hα).info μ = (α : ℝ) * π.info μ + (1 - (α : ℝ)) * σ.info μ := by
  rw [info_eq_sum, info_eq_sum, info_eq_sum]
  exact proto_publicMix_sum π σ α hα (fun s => s.info μ)

theorem publicMix_error (g : TotalRelation X Y A B) (π σ : Protocol X Y A B) (α : NNReal)
    (hα : α ≤ 1) (μ : PMF (X × Y)) :
    protocolError g μ (publicMix π σ α hα) =
      (α : ℝ) * protocolError g μ π + (1 - (α : ℝ)) * protocolError g μ σ := by
  rw [protocolError_eq_sum, protocolError_eq_sum, protocolError_eq_sum]
  exact proto_publicMix_sum π σ α hα (fun s => lawError g (s.law μ))

end Laws

section TreeFacts
variable {X Y A B : Type}

theorem proto_run_leaf_support (pa : X → PMF A) (pb : Y → PMF B) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ ((BinaryTree.leaf pa pb).run x y).support) : z.1 = [] := by
  simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz; rfl

theorem proto_run_alice_support (bit : X → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) :
    z ∈ ((BinaryTree.alice bit l r).run x y).support ↔
      ∃ v ∈ (bit x).support, ∃ w ∈ ((if v then r else l).run x y).support, z = (v :: w.1, w.2) := by
  simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, by cases v <;> simpa using hw, rfl⟩
  · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, by cases v <;> simpa using hw, rfl⟩

theorem proto_run_bob_support (bit : Y → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) :
    z ∈ ((BinaryTree.bob bit l r).run x y).support ↔
      ∃ v ∈ (bit y).support, ∃ w ∈ ((if v then r else l).run x y).support, z = (v :: w.1, w.2) := by
  simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, by cases v <;> simpa using hw, rfl⟩
  · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, by cases v <;> simpa using hw, rfl⟩

theorem proto_length_run_le_height (t : BinaryTree X Y A B) (x : X) (y : Y) :
    ∀ z ∈ (t.run x y).support, z.1.length ≤ t.height := by
  induction t with
  | leaf pa pb => intro z hz; rw [proto_run_leaf_support pa pb x y z hz]; simp
  | alice bit l r ihl ihr =>
    intro z hz
    obtain ⟨v, _, w, hw, rfl⟩ := (proto_run_alice_support bit l r x y z).1 hz
    simp only [BinaryTree.height, List.length_cons]
    cases v
    · have := ihl w hw; omega
    · have := ihr w hw; omega
  | bob bit l r ihl ihr =>
    intro z hz
    obtain ⟨v, _, w, hw, rfl⟩ := (proto_run_bob_support bit l r x y z).1 hz
    simp only [BinaryTree.height, List.length_cons]
    cases v
    · have := ihl w hw; omega
    · have := ihr w hw; omega

theorem proto_run_ne_nil_alice (bit : X → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ ((BinaryTree.alice bit l r).run x y).support) :
    z.1 ≠ [] := by
  obtain ⟨v, _, w, _, rfl⟩ := (proto_run_alice_support bit l r x y z).1 hz; simp

theorem proto_run_ne_nil_bob (bit : Y → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ ((BinaryTree.bob bit l r).run x y).support) :
    z.1 ≠ [] := by
  obtain ⟨v, _, w, _, rfl⟩ := (proto_run_bob_support bit l r x y z).1 hz; simp

/-- Padding a list into a fixed-length option vector. -/
def proto_padList (n : ℕ) (l : List Bool) : Fin n → Option Bool := fun i => l[i.val]?

theorem proto_padList_injOn (n : ℕ) : Set.InjOn (proto_padList n) {l | l.length ≤ n} := by
  intro l hl l' hl' h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · simp only [Set.mem_ofPred_eq] at hl hl'
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem proto_card_isSome_padList (n : ℕ) (l : List Bool) (hl : l.length ≤ n) :
    (Finset.univ.filter fun i : Fin n => (proto_padList n l i).isSome).card = l.length := by
  have : (Finset.univ.filter fun i : Fin n => (proto_padList n l i).isSome) =
      Finset.univ.filter fun i : Fin n => (i : ℕ) < l.length := by
    ext i; simp [proto_padList]
  rw [this, Fin.card_filter_val_lt]; omega

theorem proto_finiteRun_eq_map (t : BinaryTree X Y A B) (x : X) (y : Y) :
    t.finiteRun x y = (t.run x y).map (fun z => (proto_padList _ z.1, z.2)) := rfl

theorem proto_finiteRun_ne_zero (t : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ (t.run x y).support) :
    t.finiteRun x y (proto_padList _ z.1, z.2) ≠ 0 := by
  rw [← PMF.mem_support_iff, proto_finiteRun_eq_map, PMF.mem_support_map_iff]
  exact ⟨z, hz, rfl⟩

/-- Every possible execution of a tree at a possible public seed sends at most `cost` bits. -/
theorem proto_length_le_cost [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (π : Protocol X Y A B) (r : Fin π.publicSize) (hr : π.publicLaw r ≠ 0) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ ((π.tree r).run x y).support) :
    z.1.length ≤ π.cost := by
  classical
  have hlen := proto_length_run_le_height (π.tree r) x y z hz
  have hne := proto_finiteRun_ne_zero (π.tree r) x y z hz
  unfold Protocol.cost
  refine le_trans ?_ (Finset.le_sup (f := fun xy : X × Y => Finset.univ.sup fun r : Fin π.publicSize =>
      Finset.univ.sup fun z : (π.tree r).Trace × A × B =>
        if π.publicLaw r ≠ 0 ∧ (π.tree r).finiteRun xy.1 xy.2 z ≠ 0 then
          (Finset.univ.filter fun i => (z.1 i).isSome).card else 0) (Finset.mem_univ (x, y)))
  refine le_trans ?_ (Finset.le_sup (f := fun r : Fin π.publicSize =>
      Finset.univ.sup fun z : (π.tree r).Trace × A × B =>
        if π.publicLaw r ≠ 0 ∧ (π.tree r).finiteRun x y z ≠ 0 then
          (Finset.univ.filter fun i => (z.1 i).isSome).card else 0) (Finset.mem_univ r))
  refine le_trans ?_ (Finset.le_sup (f := fun z : (π.tree r).Trace × A × B =>
        if π.publicLaw r ≠ 0 ∧ (π.tree r).finiteRun x y z ≠ 0 then
          (Finset.univ.filter fun i => (z.1 i).isSome).card else 0)
        (Finset.mem_univ (proto_padList _ z.1, z.2)))
  simp only
  rw [if_pos ⟨hr, hne⟩]
  exact (proto_card_isSome_padList _ _ (by omega)).ge

end TreeFacts

section Deterministic
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem proto_run_randomize (t : DecisionTree X Y A B) (x : X) (y : Y) :
    t.randomize.run x y = PMF.pure (t.run x y) := by
  induction t with
  | leaf a b => simp [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind,
      PMF.pure_map]
  | alice f l r ihl ihr =>
    simp only [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind]
    cases f x <;> simp [ihl, ihr, PMF.pure_map]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind]
    cases f y <;> simp [ihl, ihr, PMF.pure_map]

theorem proto_randomize_law (t : DecisionTree X Y A B) (μ : PMF (X × Y)) :
    t.randomize.law μ = μ.map (fun xy => (⟨xy.1, xy.2, (t.run xy.1 xy.2).2.1,
      (t.run xy.1 xy.2).2.2, t.pad xy.1 xy.2⟩ : Record X Y A B t.randomize.Trace)) := by
  unfold BinaryTree.law BinaryTree.finiteRun
  simp_rw [proto_run_randomize, PMF.pure_map]
  rfl

theorem proto_decision_law (t : DecisionTree X Y A B) (μ : PMF (X × Y)) :
    t.protocol.law μ = (t.randomize.law μ).map (t.protocol.embed
      ((Fintype.equivFin Unit) ())) := by
  rw [law_eq_bind]
  show (((PMF.pure ()).map (Fintype.equivFin Unit))).bind _ = _
  rw [PMF.pure_map]
  exact PMF.pure_bind (α := Fin t.protocol.publicSize) ((Fintype.equivFin Unit) ()) _

/-- The protocol law of a deterministic tree is a pushforward of the input law. -/
theorem decision_law_prob (t : DecisionTree X Y A B) (μ : PMF (X × Y))
    (E : X → Y → A → B → t.randomize.Trace → Prop) :
    prob (t.protocol.law μ) (fun z => E z.x z.y z.a z.b z.v.2) =
      prob μ (fun xy => E xy.1 xy.2 (t.run xy.1 xy.2).2.1 (t.run xy.1 xy.2).2.2
        (t.pad xy.1 xy.2)) := by
  rw [proto_decision_law]
  refine (prob_map _ _ _).trans ?_
  rw [proto_randomize_law]
  exact prob_map _ _ _

theorem proto_decision_withPublic (t : DecisionTree X Y A B) :
    t.protocol = Protocol.withPublic (PMF.pure ()) (fun _ : Unit => t.randomize) := rfl

/-- Information cost of a deterministic tree in terms of its padded transcript. -/
theorem decision_info (t : DecisionTree X Y A B) (μ : PMF (X × Y)) :
    t.protocol.info μ =
      cmi μ Prod.fst (fun xy => t.pad xy.1 xy.2) Prod.snd +
      cmi μ Prod.snd (fun xy => t.pad xy.1 xy.2) Prod.fst := by
  rw [proto_decision_withPublic, withPublic_info]
  simp only [Fintype.univ_unit, Finset.sum_singleton, PMF.pure_apply, if_true, ENNReal.toReal_one,
    one_mul]
  unfold BinaryTree.info
  rw [proto_randomize_law, cmi_map, cmi_map]

theorem decision_error (g : TotalRelation X Y A B) (t : DecisionTree X Y A B)
    (μ : PMF (X × Y)) :
    protocolError g μ t.protocol =
      prob μ (fun xy => ¬ g.accepts xy.1 xy.2 (t.run xy.1 xy.2).2.1 (t.run xy.1 xy.2).2.2) := by
  rw [proto_decision_withPublic, withPublic_error]
  simp only [Fintype.univ_unit, Finset.sum_singleton, PMF.pure_apply, if_true, ENNReal.toReal_one,
    one_mul]
  unfold lawError
  rw [proto_randomize_law, prob_map]

theorem decision_length_le_cost (t : DecisionTree X Y A B) (x : X) (y : Y) :
    (t.run x y).1.length ≤ t.protocol.cost := by
  refine proto_length_le_cost t.protocol ((Fintype.equivFin Unit) ()) ?_ x y (t.run x y) ?_
  · show ((PMF.pure ()).map (Fintype.equivFin Unit)) _ ≠ 0
    rw [PMF.pure_map]; exact PMF.pure_apply_self (α := Fin t.protocol.publicSize) _ ▸ one_ne_zero
  · show t.run x y ∈ (t.randomize.run x y).support
    rw [proto_run_randomize]; simp

end Deterministic

section ZeroCost
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem proto_leaf_card (t : BinaryTree X Y A B) (h : ∃ a b, t = .leaf a b) (x : X) (y : Y)
    (z : t.Trace × A × B) (hz : t.finiteRun x y z ≠ 0) :
    (Finset.univ.filter fun i => (z.1 i).isSome).card = 0 := by
  obtain ⟨pa, pb, rfl⟩ := h
  rw [← PMF.mem_support_iff, proto_finiteRun_eq_map, PMF.mem_support_map_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have := proto_run_leaf_support pa pb x y w hw
  rw [proto_card_isSome_padList _ _ (by rw [this]; simp), this]; rfl

theorem proto_isLeaf_of (t : BinaryTree X Y A B) (x : X) (y : Y)
    (h : ∀ z : t.Trace × A × B, t.finiteRun x y z ≠ 0 →
      (Finset.univ.filter fun i => (z.1 i).isSome).card = 0) :
    ∃ a b, t = .leaf a b := by
  obtain ⟨w, hw⟩ := (t.run x y).support_nonempty
  have hne := proto_finiteRun_ne_zero t x y w hw
  have hc := h _ hne
  rw [proto_card_isSome_padList _ _ (by have := proto_length_run_le_height t x y w hw; omega)]
    at hc
  cases t with
  | leaf pa pb => exact ⟨pa, pb, rfl⟩
  | alice bit l r => exact absurd (List.length_eq_zero_iff.1 hc) (proto_run_ne_nil_alice bit l r x y w hw)
  | bob bit l r => exact absurd (List.length_eq_zero_iff.1 hc) (proto_run_ne_nil_bob bit l r x y w hw)

/-- A zero-cost protocol uses only leaves at every possible public seed. -/
theorem cost_eq_zero_iff (π : Protocol X Y A B) :
    π.cost = 0 ↔ ∀ r, π.publicLaw r ≠ 0 → ∃ a b, π.tree r = .leaf a b := by
  classical
  unfold Protocol.cost
  rw [← Nat.le_zero]
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h r hr
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
    apply proto_isLeaf_of (π.tree r) x0 y0
    intro z hz
    have := h (x0, y0) r z
    rw [if_pos ⟨hr, hz⟩] at this
    omega
  · intro h xy r z
    split_ifs with hc
    · rw [proto_leaf_card (π.tree r) (h r hc.1) xy.1 xy.2 z hc.2]
    · exact le_rfl

theorem proto_leaf_info (t : BinaryTree X Y A B) (h : ∃ a b, t = .leaf a b) (μ : PMF (X × Y)) :
    t.info μ = 0 := by
  obtain ⟨pa, pb, rfl⟩ := h
  have hv : ∀ z ∈ ((BinaryTree.leaf pa pb : BinaryTree X Y A B).law μ).support,
      z.v = proto_padList _ [] := by
    intro z hz
    unfold BinaryTree.law at hz
    rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨xy, _, hz⟩ := hz
    rw [PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [proto_finiteRun_eq_map, PMF.mem_support_map_iff] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    show proto_padList _ u.1 = _
    rw [proto_run_leaf_support pa pb _ _ u hu]
  unfold BinaryTree.info
  rw [cmi_eq_zero_of_ae_right _ _ _ _ (fun _ => proto_padList _ []) (fun z hz => hv z hz),
    cmi_eq_zero_of_ae_right _ _ _ _ (fun _ => proto_padList _ []) (fun z hz => hv z hz), add_zero]

theorem info_eq_zero_of_cost_eq_zero (π : Protocol X Y A B) (h : π.cost = 0)
    (μ : PMF (X × Y)) : π.info μ = 0 := by
  rw [info_eq_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : π.publicLaw r = 0
  · simp [hr]
  · rw [proto_leaf_info _ ((cost_eq_zero_iff π).1 h r hr) μ, mul_zero]

/-- Averaging: randomized local outputs never beat the best deterministic ones. -/
theorem proto_avg (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (P : X → A → ℝ)
    (hP : ∀ x a, 0 ≤ P x a) (hP1 : ∀ x, ∑ a, P x a = 1) (Q : Y → B → ℝ)
    (hQ : ∀ y b, 0 ≤ Q y b) (hQ1 : ∀ y, ∑ b, Q y b = 1) (I : X → Y → A → B → ℝ) :
    ∃ (a : X → A) (b : Y → B),
      ∑ x, ∑ y, w x y * ∑ a', P x a' * ∑ b', Q y b' * I x y a' b' ≤
        ∑ x, ∑ y, w x y * I x y (a x) (b y) := by
  classical
  set F : X → A → ℝ := fun x a' => ∑ y, w x y * ∑ b', Q y b' * I x y a' b' with hF
  have ha : ∀ x, ∃ a' : A, ∀ a'' : A, F x a'' ≤ F x a' := fun x => by
    obtain ⟨a', _, h⟩ := Finset.exists_max_image Finset.univ (F x) Finset.univ_nonempty
    exact ⟨a', fun a'' => h a'' (Finset.mem_univ _)⟩
  choose a hamax using ha
  set G : Y → B → ℝ := fun y b' => ∑ x, w x y * I x y (a x) b' with hG
  have hb : ∀ y, ∃ b' : B, ∀ b'' : B, G y b'' ≤ G y b' := fun y => by
    obtain ⟨b', _, h⟩ := Finset.exists_max_image Finset.univ (G y) Finset.univ_nonempty
    exact ⟨b', fun b'' => h b'' (Finset.mem_univ _)⟩
  choose b hbmax using hb
  refine ⟨a, b, ?_⟩
  have step1 : ∑ x, ∑ y, w x y * ∑ a', P x a' * ∑ b', Q y b' * I x y a' b' =
      ∑ x, ∑ a', P x a' * F x a' := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring
  have step2 : ∑ x, ∑ a', P x a' * F x a' ≤ ∑ x, F x (a x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    calc ∑ a', P x a' * F x a' ≤ ∑ a', P x a' * F x (a x) :=
          Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (hamax x a') (hP x a')
      _ = F x (a x) := by rw [← Finset.sum_mul, hP1, one_mul]
  have step3 : ∑ x, F x (a x) = ∑ y, ∑ b', Q y b' * G y b' := by
    simp only [hF, hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have step4 : ∑ y, ∑ b', Q y b' * G y b' ≤ ∑ y, G y (b y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    calc ∑ b', Q y b' * G y b' ≤ ∑ b', Q y b' * G y (b y) :=
          Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left (hbmax y b') (hQ y b')
      _ = G y (b y) := by rw [← Finset.sum_mul, hQ1, one_mul]
  have step5 : ∑ y, G y (b y) = ∑ x, ∑ y, w x y * I x y (a x) (b y) := by
    simp only [hG]; rw [Finset.sum_comm]
  rw [step1]; linarith [step2, step3, step4, step5]

open Classical in
theorem proto_prob_pair (μ : PMF (X × Y)) (E : X → Y → Prop) :
    prob μ (fun xy => E xy.1 xy.2) =
      ∑ x, ∑ y, (μ (x, y)).toReal * (if E x y then 1 else 0) := by
  classical
  rw [prob_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem proto_le_gameValue (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (a : X → A) (b : Y → B) :
    prob μ (fun xy => g.accepts xy.1 xy.2 (a xy.1) (b xy.2)) ≤ gameValue g μ := by
  classical
  apply le_csSup
  · have : {s | ∃ (a : X → A) (b : Y → B),
        s = prob μ (fun xy => g.accepts xy.1 xy.2 (a xy.1) (b xy.2))} =
        Set.range (fun ab : (X → A) × (Y → B) =>
          prob μ (fun xy => g.accepts xy.1 xy.2 (ab.1 xy.1) (ab.2 xy.2))) := by
      ext s; simp [eq_comm]
    rw [this]
    exact (Set.finite_range _).bddAbove
  · exact ⟨a, b, rfl⟩

theorem gameValue_attained (g : TotalRelation X Y A B) (μ : PMF (X × Y)) :
    ∃ (a : X → A) (b : Y → B),
      gameValue g μ = prob μ (fun xy => g.accepts xy.1 xy.2 (a xy.1) (b xy.2)) := by
  classical
  have hS : {s | ∃ (a : X → A) (b : Y → B),
      s = prob μ (fun xy => g.accepts xy.1 xy.2 (a xy.1) (b xy.2))} =
      Set.range (fun ab : (X → A) × (Y → B) =>
        prob μ (fun xy => g.accepts xy.1 xy.2 (ab.1 xy.1) (ab.2 xy.2))) := by
    ext s; simp [eq_comm]
  have hmem := Set.Nonempty.csSup_mem (s := {s | ∃ (a : X → A) (b : Y → B),
      s = prob μ (fun xy => g.accepts xy.1 xy.2 (a xy.1) (b xy.2))})
    ⟨_, Classical.arbitrary _, Classical.arbitrary _, rfl⟩ (by rw [hS]; exact Set.finite_range _)
  exact hmem

open Classical in
theorem proto_leaf_success (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (pa : X → PMF A)
    (pb : Y → PMF B) :
    prob ((BinaryTree.leaf pa pb : BinaryTree X Y A B).law μ)
        (fun z => g.accepts z.x z.y z.a z.b) =
      ∑ x, ∑ y, (μ (x, y)).toReal * ∑ a', (pa x a').toReal * ∑ b', (pb y b').toReal *
        (if g.accepts x y a' b' then 1 else 0) := by
  classical
  unfold BinaryTree.law
  rw [prob_bind, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [prob_map, proto_finiteRun_eq_map]
  unfold BinaryTree.run
  rw [PMF.map_bind, prob_bind]
  refine Finset.sum_congr rfl fun a' _ => ?_
  congr 1
  rw [PMF.map_comp, prob_map, prob_def]
  refine Finset.sum_congr rfl fun b' _ => ?_
  split_ifs <;> simp_all

theorem proto_leaf_error_ge (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (t : BinaryTree X Y A B) (h : ∃ a b, t = .leaf a b) :
    gap g μ ≤ lawError g (t.law μ) := by
  obtain ⟨pa, pb, rfl⟩ := h
  classical
  unfold lawError gap
  rw [prob_not, proto_leaf_success]
  obtain ⟨a, b, hab⟩ := proto_avg (fun x y => (μ (x, y)).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (fun x a' => (pa x a').toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (fun x => pmf_sum_toReal (pa x)) (fun y b' => (pb y b').toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun y => pmf_sum_toReal (pb y))
    (fun x y a' b' => if g.accepts x y a' b' then (1 : ℝ) else 0)
  have h1 := proto_le_gameValue g μ a b
  rw [proto_prob_pair μ (fun x y => g.accepts x y (a x) (b y))] at h1
  have h2 : ∑ x, ∑ y, (μ (x, y)).toReal * ∑ a', (pa x a').toReal * ∑ b', (pb y b').toReal *
      (if g.accepts x y a' b' then (1 : ℝ) else 0) ≤ gameValue g μ := by
    refine le_trans ?_ h1
    convert hab using 1
  linarith

/-- No zero-cost protocol beats the zero-message value. -/
theorem gap_le_error_of_cost_eq_zero (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (π : Protocol X Y A B) (h : π.cost = 0) : gap g μ ≤ protocolError g μ π := by
  rw [protocolError_eq_sum]
  calc gap g μ = ∑ r, (π.publicLaw r).toReal * gap g μ := by
        rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : π.publicLaw r = 0
      · simp [hr]
      · exact mul_le_mul_of_nonneg_left
          (proto_leaf_error_ge g μ _ ((cost_eq_zero_iff π).1 h r hr)) ENNReal.toReal_nonneg

theorem leaf_protocol_cost (a : X → A) (b : Y → B) :
    (DecisionTree.leaf a b : DecisionTree X Y A B).protocol.cost = 0 :=
  (cost_eq_zero_iff _).2 fun _ _ => ⟨_, _, rfl⟩

theorem leaf_protocol_error (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (a : X → A)
    (b : Y → B) :
    protocolError g μ (DecisionTree.leaf a b : DecisionTree X Y A B).protocol =
      1 - prob μ (fun xy => g.accepts xy.1 xy.2 (a xy.1) (b xy.2)) := by
  rw [decision_error]; exact prob_not _ _

end ZeroCost


end CommThresholdPR.StrongConverse


