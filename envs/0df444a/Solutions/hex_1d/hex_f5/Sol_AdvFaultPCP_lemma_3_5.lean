-- Prove2me | solution 1 for AdvFaultPCP.lemma_3_5
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T09:07:15.580409+00:00
-- url     : https://prove2.me/submissions/07a47373-6240-4841-a856-a90173d388a5

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP Circuit

namespace L35Dis

/-- The zero code `⊥ ⊆ 𝔽₂^1` with its (unique) encoding map from `𝔽₂^0`. -/
noncomputable def enc0 : (Fin 0 → ZMod 2) ≃ₗ[ZMod 2] (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) :=
  LinearEquiv.ofSubsingleton _ _

lemma enc0_eq (x : Fin 0 → ZMod 2) : ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
    Fin 1 → ZMod 2) = 0 :=
  (Submodule.mem_bot _).1 (enc0 x).2

lemma dist_bot (d : ℝ) : DistAtLeast (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) d := by
  intro c hc hne
  exact absurd ((Submodule.mem_bot _).1 hc) hne

/-- The decoder: `Term` on the single dit, then `Init`. -/
def decT : Circuit (ZMod 2) (Fin 1) where
  T := 2
  act := fun t => if t = 1 then ∅ else Finset.univ
  layer := fun _ _ => 0

lemma decT_act0 : decT.act 0 = Finset.univ := by simp [decT]
lemma decT_act1 : decT.act 1 = ∅ := by simp [decT]
lemma decT_act2 : decT.act 2 = Finset.univ := by simp [decT]

lemma decT_uses : UsesGateSet decT ({Gate.init, Gate.term} : Set (Gate (ZMod 2))) := by
  intro t ht
  have ht' : t < 2 := ht
  interval_cases t
  · -- layer 1: `Term` on dit 0
    refine ⟨1, fun _ => ⟨Gate.term, fun _ => 0, Fin.elim0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a, i⟩ ⟨b, j⟩ _
      have hab : a = b := Subsingleton.elim _ _
      subst hab
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rfl
    · rw [decT_act0, Finset.coe_univ]
      apply Set.eq_univ_of_forall
      intro j
      exact ⟨⟨0, ⟨0, by decide⟩⟩, Subsingleton.elim _ _⟩
    · rintro ⟨a, i⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · rw [decT_act1, Finset.coe_empty]
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨⟨a, i⟩, _⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · intro a l _ h2
      exact absurd h2 (Nat.not_lt_zero _)
    · intro s _ a k
      exact absurd k.isLt (Nat.not_lt_zero _)
    · intro a
      exact Or.inl (Or.inr rfl)
  · -- layer 2: `Init` on dit 0
    refine ⟨1, fun _ => ⟨Gate.init, Fin.elim0, fun _ => 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨a, i⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · rw [decT_act1, Finset.coe_empty]
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨⟨a, i⟩, _⟩
      exact absurd i.isLt (Nat.not_lt_zero _)
    · rintro ⟨a, i⟩ ⟨b, j⟩ _
      have hab : a = b := Subsingleton.elim _ _
      subst hab
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rfl
    · rw [decT_act2, Finset.coe_univ]
      apply Set.eq_univ_of_forall
      intro j
      exact ⟨⟨0, ⟨0, by decide⟩⟩, Subsingleton.elim _ _⟩
    · intro a l h1 _
      exact absurd h1 (Nat.not_lt_zero _)
    · intro s _ a k
      rfl
    · intro a
      exact Or.inl (Or.inl rfl)

lemma decT_run2 (Fa : Fault (ZMod 2) (Fin 1)) (y : Fin 1 → ZMod 2) :
    decT.runF Fa y 2 = mask (decT.act 2) (Fa 1 (mask (decT.act 2) 0)) := rfl

/-- `Term ; Init` is a radius-`λ` decoder of the zero code for every `λ`. -/
lemma decT_radius (lam : ℝ) :
    IsRadiusDecoder (fun x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2)) lam decT id id := by
  refine ⟨⟨Function.injective_id, ?_, Function.injective_id, ?_⟩, ?_, ?_⟩
  · rw [decT_act0, Finset.coe_univ, Set.range_id]
  · rw [show decT.T = 2 from rfl, decT_act2, Finset.coe_univ, Set.range_id]
  · intro x
    refine ⟨fun x => x, rfl, ?_⟩
    funext i
    show decT.runF noFault (push id (((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2))) 2 (id i) = ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2) i
    rw [decT_run2, enc0_eq]
    simp [mask, noFault, decT_act2]
  · intro x y _ Fa hav
    refine ⟨_, ⟨fun x => x, rfl, rfl⟩, ?_⟩
    intro E hE hsub
    have hpos : 0 < E.card := by
      have : (1 : ℝ) ≤ E.card := hE
      exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hsupp := hsub (Finset.mem_coe.mpr hi)
    apply hsupp
    -- the output is `0`, since the fault does not act at timestep 2
    have hnot : (i, 2) ∉ decT.faultSupp Fa := by
      intro hmem
      apply hav (({i} : Finset (Fin 1)).image (fun j => (j, 2)))
        ⟨2, by norm_num, le_rfl, {i}, by simp [atLeast], rfl⟩
      intro p hp
      simp only [Finset.coe_image, Finset.coe_singleton, Set.image_singleton,
        Set.mem_singleton_iff] at hp
      rw [hp]
      exact hmem
    have hfa : Fa 1 0 i = 0 := by
      by_contra hne
      apply hnot
      refine ⟨by norm_num, le_rfl, by rw [decT_act2]; exact Finset.mem_univ _, 0, fun _ _ => rfl, ?_⟩
      exact hne
    show decT.runF Fa (push id y) 2 (id i) - ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) :
      Fin 1 → ZMod 2) i = 0
    rw [decT_run2, enc0_eq, decT_act2]
    have hm : mask (Finset.univ : Finset (Fin 1)) (0 : Fin 1 → ZMod 2) = 0 := by
      funext j; simp [mask]
    rw [hm]
    simp only [mask, Finset.mem_univ, if_true, id, Pi.zero_apply, sub_zero]
    exact hfa

end L35Dis

open L35Dis

theorem solution : ¬ (∀ {F : Type} [Field F] [Fintype F] (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (k : Fin u → ℕ) (C : Fin u → Submodule F (Fin n → F))
    (Enc : ∀ i, (Fin (k i) → F) ≃ₗ[F] C i) (hC : ∀ i, DistAtLeast (C i) (d : ℝ))
    (lamDec : ℝ) (hlam : 1 ≤ lamDec) (NDec : Type) [Fintype NDec] (TDec : ℕ) (hTDec : 1 ≤ TDec)
    (GDec : Set (Gate F)) (Dec : Fin u → Circuit F NDec) (dein deout : Fin u → Fin n → NDec)
    (hDec : ∀ i, IsRadiusDecoder (fun x => (Enc i x : Fin n → F)) lamDec (Dec i) (dein i)
      (deout i) ∧ (Dec i).T = TDec ∧ UsesGateSet (Dec i) GDec)
    (lamRun : ℝ) (hrun : 0 ≤ lamRun),
    ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein eout : (Fin u → Fin n) → N'),
      Fintype.card N' = n ^ (u - 1) * Fintype.card NDec ∧ R.T = u * TDec ∧ UsesGateSet R GDec ∧
      IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast ((lamDec / 2) ^ u)⟩
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)),
          atLeast (((2 ^ u + 1) / (lamDec / (2 * n))) ^ u * (u : ℝ) ^ 2 * n * TDec * lamRun)⟩
        {fun x => x}) := by
  intro h
  classical
  obtain ⟨N', _, R, ein, eout, hcard, hT, -, hFT⟩ :=
    h (F := ZMod 2) 1 1 1 le_rfl le_rfl le_rfl (fun _ => 0) (fun _ => ⊥) (fun _ => enc0)
      (fun _ => dist_bot _) 100 (by norm_num) (Fin 1) 2 (by norm_num) {Gate.init, Gate.term}
      (fun _ => decT) (fun _ => id) (fun _ => id) (fun _ => ⟨decT_radius 100, rfl, decT_uses⟩)
      2 (by norm_num)
  have hT2 : R.T = 2 := by rw [hT]
  have hcard1 : Fintype.card N' = 1 := by rw [hcard]; simp
  -- the message, the (corrupted) input word and the fault
  let x : ((i : Fin 1) → Fin ((fun _ => 0) i)) → ZMod 2 := fun _ => 0
  let y : (Fin 1 → Fin 1) → ZMod 2 := fun _ => 1
  let Fa : Fault (ZMod 2) N' := fun _ _ _ => 1
  have henc : ∀ z : ((i : Fin 1) → Fin ((fun _ => 0) i)) → ZMod 2,
      tensorEnc (fun _ => 0) (fun _ => 1)
        (fun i x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) : Fin 1 → ZMod 2)) z
        = 0 := by
    intro z
    funext j
    exact Finset.sum_eq_zero (fun m _ => absurd (m 0).isLt (Nat.not_lt_zero _))
  have hdevIn : IsDev (atLeast (((100 : ℝ) / 2) ^ 1))
      {tensorEnc (fun _ => 0) (fun _ => 1)
        (fun i x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) : Fin 1 → ZMod 2)) x}
      y := by
    refine ⟨_, rfl, ?_⟩
    intro E hE _
    have h1 : E.card ≤ 1 := by
      have := Finset.card_le_univ E
      simpa using this
    have h2 : ((100 : ℝ) / 2) ^ 1 ≤ E.card := hE
    have h3 : (E.card : ℝ) ≤ 1 := by exact_mod_cast h1
    norm_num at h2
    linarith
  have havoid : Avoids (perStep (atLeast 2) R.T) (R.faultSupp Fa) := by
    intro E hE _
    obtain ⟨t, _, _, E0, hE0, rfl⟩ := hE
    have h1 : E0.card ≤ 1 := by
      have := Finset.card_le_univ E0
      rw [hcard1] at this
      exact this
    have h2 : (2 : ℝ) ≤ E0.card := hE0
    have h3 : (E0.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have hdev := hFT.2.2 x y hdevIn Fa havoid
  obtain ⟨c, hc, hav⟩ := hdev
  obtain ⟨o, ho, rfl⟩ := hc
  rw [Set.mem_singleton_iff] at ho
  subst ho
  -- the output word is `1` at the unique codeword dit
  let p : Fin 1 → Fin 1 := fun _ => 0
  have hmemOut : eout p ∈ R.act 2 := by
    have : eout p ∈ Set.range eout := ⟨p, rfl⟩
    rw [hFT.1.2.2.2, hT2] at this
    exact this
  have hout : R.outF Fa ein eout y p = 1 := by
    show R.runF Fa (push ein y) R.T (eout p) = 1
    rw [hT2]
    show mask (R.act (1 + 1)) (Fa 1 (mask (R.act (1 + 1))
      (R.layer 1 (R.runF Fa (push ein y) 1)))) (eout p) = 1
    simp [mask, hmemOut, Fa]
  apply hav {p}
  · simp only [atLeast, Set.mem_setOf_eq, Finset.card_singleton]
    norm_num
  · intro q hq
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hq
    subst hq
    show R.outF Fa ein eout y p - (tensorEnc (fun _ => 0) (fun _ => 1)
      (fun i x => ((enc0 x : (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) : Fin 1 → ZMod 2)) x) p ≠ 0
    rw [hout, henc]
    decide
