-- Prove2me | solution 1 for Gratzer2026.part1_bound
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:51:46.753484+00:00
-- url     : https://prove2.me/submissions/cac84a19-7ebd-4fde-beae-ab21982becf3

import Theorems.hex_cc.hex_c4.Thm_Gratzer2026_joinReducible_of_sublattice
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

noncomputable section
open Classical
namespace Sharp
variable {A : Type*} [Lattice A]

abbrev J (A : Type*) [Lattice A] := {x : A // ¬ JoinReducible x}

def hit (c : LatticeCon A) (x : J A) := ∃ z, z < x.val ∧ c.r z x.val

def lump (P : LatticeCon A → Prop) : LatticeCon A where
  r a b := ∀ Q : A → Prop, (∀ c, P c → ∀ u v, c.r u v → (Q u ↔ Q v)) → (Q a ↔ Q b)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h Q e => (h Q e).symm,
    fun h k Q e => (h Q e).trans (k Q e)⟩
  sup := by
    intro a b d e h k Q w
    exact (h (fun z => Q (z ⊔ d)) (fun c hc u v r => w c hc _ _ (c.sup r (c.refl d)))).trans
      (k (fun z => Q (b ⊔ z)) (fun c hc u v r => w c hc _ _ (c.sup (c.refl b) r)))
  inf := by
    intro a b d e h k Q w
    exact (h (fun z => Q (z ⊓ d)) (fun c hc u v r => w c hc _ _ (c.inf r (c.refl d)))).trans
      (k (fun z => Q (b ⊓ z)) (fun c hc u v r => w c hc _ _ (c.inf (c.refl b) r)))

lemma cross {c : LatticeCon A} {x : J A} {a b : A} (h : c.r a b) (ha : x.val ≤ a)
    (hb : ¬ x.val ≤ b) : hit c x := by
  refine ⟨_, inf_lt_left.mpr hb, ?_⟩
  simpa [inf_eq_left.mpr ha] using c.inf (c.refl x.val) (c.symm h)

lemma lump_hit (P : LatticeCon A → Prop) (x : J A) :
    hit (lump P) x ↔ ∃ c, P c ∧ hit c x := by
  constructor
  · rintro ⟨z,hz,h⟩
    by_contra! bad
    apply hz.not_ge
    exact (h (x.val ≤ ·) (fun c hc _ _ e =>
      ⟨fun a => by_contra fun b => bad c hc (cross e a b),
       fun b => by_contra fun a => bad c hc (cross (c.symm e) b a)⟩)).mpr le_rfl
  · rintro ⟨c,hc,z,hz,r⟩
    exact ⟨z,hz,fun _ w => w c hc _ _ r⟩

variable [Finite A]

lemma distinguish (c : LatticeCon A) {a b : A} (hab : a ≤ b) (h : ¬ c.r a b) :
    ∃ x : J A, x.val ≤ b ∧ ¬ x.val ≤ a ∧ ¬ hit c x := by
  obtain ⟨z,⟨ha,hb,hn⟩,hm⟩ := (Set.toFinite {z | a ≤ z ∧ z ≤ b ∧ ¬ c.r z b}).exists_maximal
    ⟨a,le_rfl,hab,h⟩
  obtain ⟨f,⟨hf,hnf⟩,hmin⟩ := (Set.toFinite {f | f ≤ b ∧ ¬ f ≤ z}).exists_minimal
    ⟨b,le_rfl,fun e => hn (by rw [le_antisymm hb e])⟩
  have low : ∀ u, u < f → u ≤ z := fun u hu => by_contra fun e =>
    hu.not_ge (hmin ⟨hu.le.trans hf,e⟩ hu.le)
  have irr : ¬ JoinReducible f := by
    rintro ⟨u,v,hu,hv,e⟩
    exact hnf (e ▸ sup_le (low u hu) (low v hv))
  refine ⟨⟨f,irr⟩,hf,fun e => hnf (e.trans ha),?_⟩
  rintro ⟨u,hu,r⟩
  have hz : c.r z (z ⊔ f) := by simpa [sup_eq_left.mpr (low u hu)] using c.sup (c.refl z) r
  exact hnf (le_sup_right.trans (hm ⟨ha.trans le_sup_left, sup_le hb hf,
    fun e => hn (c.trans hz e)⟩ le_sup_left))

lemma extC {c d : LatticeCon A} (h : ∀ x, hit c x ↔ hit d x) : c = d := by
  have aux (p q : LatticeCon A) (w : ∀ x, hit p x → hit q x) (a b : A) (r : p.r a b) : q.r a b := by
    rw [← q.r_inf_sup_iff]
    by_contra bad
    obtain ⟨x,hx,hn,he⟩ := distinguish q inf_le_sup bad
    exact he (w x (cross (p.symm (p.r_inf_sup_iff.mpr r)) hx hn))
  have e : c.r = d.r := funext fun a => funext fun b => propext
    ⟨aux c d (fun x => (h x).mp) a b,aux d c (fun x => (h x).mpr) a b⟩
  cases c; cases d; congr; exact Setoid.ext fun a b => by rw [e]

variable (S : Sublattice A)

def grp (x : J S) (f : J A) := f.val ≤ x.val.val ∧ ∀ z : S, z < x.val → ¬ f.val ≤ z.val

omit [Finite A] in
lemma unique {x y : J S} {f : J A} (a : grp S x f) (b : grp S y f) : x = y := by
  have e : f.val ≤ (x.val ⊓ y.val : S).val := le_inf a.1 b.1
  exact Subtype.ext (le_antisymm (by_contra fun h => a.2 _ (inf_lt_left.mpr h) e)
    (by_contra fun h => b.2 _ (inf_lt_right.mpr h) e))

def restrict (c : LatticeCon A) : LatticeCon S where
  r a b := c.r a.val b.val
  iseqv := ⟨fun _ => c.refl _,fun e => c.symm e,fun e d => c.trans e d⟩
  inf := fun h k => c.inf h k
  sup := fun h k => c.sup h k

lemma readGroup (c : LatticeCon A) (x : J S) :
    hit (restrict S c) x ↔ ∀ f, grp S x f → hit c f := by
  constructor
  · rintro ⟨z,hz,r⟩ f hf
    exact cross (c.symm r) hf.1 (hf.2 z hz)
  · intro h
    by_cases e : ∃ z : S, z < x.val
    · obtain ⟨a,ha,hm⟩ := (Set.toFinite {z : S | z < x.val}).exists_maximal e
      refine ⟨a,ha,?_⟩
      by_contra bad
      obtain ⟨f,hf,hn,he⟩ := distinguish c (show a.val ≤ x.val.val from ha.le) bad
      apply he (h f ⟨hf,?_⟩)
      intro z hz hle
      have lt : a ⊔ z < x.val := lt_of_le_of_ne (sup_le ha.le hz.le)
        (fun eq => x.property ⟨a,z,ha,hz,eq⟩)
      exact hn (hle.trans (show z ≤ a from le_sup_right.trans (hm lt le_sup_left)))
    · obtain ⟨b,_,hb⟩ := (Set.toFinite (Set.univ : Set A)).exists_minimal ⟨x.val.val,trivial⟩
      have bot : ∀ z : A, b ≤ z := fun z => (hb (Set.mem_univ (b ⊓ z)) inf_le_left).trans inf_le_right
      have irr : ¬ JoinReducible b := by rintro ⟨u,_,hu,_⟩; exact hu.not_ge (bot u)
      obtain ⟨z,hz,_⟩ := h ⟨b,irr⟩ ⟨bot _,fun z hz => (e ⟨z,hz⟩).elim⟩
      exact (hz.not_ge (bot z)).elim

variable {S}

def req (x y : J A) := ∀ c : LatticeCon A, hit c x → hit c y

lemma transfer {x y : J S} (h : req x y) {f : J A} (hf : grp S y f) :
    ∃ g, grp S x g ∧ req g f := by
  by_contra! bad
  let P : LatticeCon A → Prop := fun c => ¬ hit c f
  have hx : hit (restrict S (lump P)) x := by
    apply (readGroup S _ _).mpr
    intro g hg
    apply (lump_hit P g).mpr
    have b := bad g hg
    unfold req at b
    push Not at b
    obtain ⟨c,hc,hn⟩ := b
    exact ⟨c,hn,hc⟩
  obtain ⟨_,hn,he⟩ := (lump_hit P f).mp ((readGroup S _ _).mp (h _ hx) f hf)
  exact hn he

noncomputable def idx (x : J A) : ℕ := (Finite.exists_equiv_fin (J A)).choose_spec.some x |>.val

lemma idx_inj : Function.Injective (idx (A := A)) := by
  intro x y h
  exact (Finite.exists_equiv_fin (J A)).choose_spec.some.injective (Fin.ext h)

def prior (x y : J A) := req x y ∧ (¬ req y x ∨ idx y < idx x)

lemma prior_trans {x y z : J A} (h : prior x y) (k : prior y z) : prior x z := by
  refine ⟨fun c hc => k.1 c (h.1 c hc), or_iff_not_imp_left.mpr ?_⟩
  intro e
  have ez := not_not.mp e
  exact lt_trans (k.2.resolve_left (not_not.mpr (fun c hc => h.1 c (ez c hc))))
    (h.2.resolve_left (not_not.mpr (fun c hc => ez c (k.1 c hc))))

lemma prior_irrefl (x : J A) : ¬ prior x x := fun h => (h.2.resolve_left (not_not.mpr h.1)).false

def rank (x : J A) := Nat.card {y // prior x y}

lemma rank_lt {x y : J A} (h : prior x y) : rank y < rank x := by
  let i : {z // prior y z} → {z // prior x z} := fun z => ⟨z.val,prior_trans h z.property⟩
  let _ := Fintype.ofFinite A
  unfold rank
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective i
  · exact fun _ _ e => Subtype.ext (congrArg (fun v : {z // prior x z} => v.val) e)
  · intro hs
    obtain ⟨z,hz⟩ := hs ⟨y,h⟩
    have e : z.val = y := congrArg (fun v : {z // prior x z} => v.val) hz
    have p := z.property
    rw [e] at p
    exact prior_irrefl y p

lemma group_ne (x : J S) : ∃ g, grp S x g := by
  by_contra! h
  let c := LatticeCon.ker (LatticeHom.id A)
  obtain ⟨z,hz,r⟩ := (readGroup S c x).mpr (fun f hf => (h f hf).elim)
  exact hz.ne (Subtype.ext r)

def forced (c : LatticeCon A) (x : J S) (g : J A) :=
  (∀ d, ¬ hit d g) ∨ ∃ y, prior x y ∧ ∃ f, grp S y f ∧ ¬ hit c f ∧ req g f

def pivot (c : LatticeCon A) (x : J S) : J A :=
  if e : ∃ g, grp S x g ∧ forced c x g then e.choose else (group_ne x).choose

lemma pivot_grp (c : LatticeCon A) (x : J S) : grp S x (pivot c x) := by
  unfold pivot
  split
  · rename_i h; exact h.choose_spec.1
  · exact (group_ne x).choose_spec

lemma freeBit (c : LatticeCon A) (x : J S) (h : hit c (pivot c x)) :
    (∃ d : LatticeCon S, hit d x) ∧ ∀ y, prior x y → hit (restrict S c) y := by
  have free : ¬ ∃ g, grp S x g ∧ forced c x g := by
    intro e
    unfold pivot at h
    rw [dif_pos e] at h
    rcases e.choose_spec.2 with q|⟨y,_,f,_,hn,r⟩
    · exact q c h
    · exact hn (r c h)
  constructor
  · refine ⟨restrict S (lump (fun _ => True)),(readGroup S _ _).mpr ?_⟩
    intro g hg
    apply (lump_hit _ _).mpr
    by_contra! e
    exact free ⟨g,hg,Or.inl (fun d => e d trivial)⟩
  · intro y hy
    apply (readGroup S _ _).mpr
    intro f hf
    obtain ⟨g,hg,r⟩ := transfer hy.1 hf
    exact by_contra fun e => free ⟨g,hg,Or.inr ⟨y,hy,f,hf,e,r⟩⟩

def out (S : Sublattice A) (c : LatticeCon A) := lump (fun d : LatticeCon S =>
  ∀ y, hit d y → (∀ z, prior y z → hit (restrict S c) z) → hit c (pivot c y))

lemma recover (c : LatticeCon A) (x : J S) : hit c (pivot c x) ↔
    hit (out S c) x ∧ ∀ y, prior x y → hit (restrict S c) y := by
  unfold out
  rw [lump_hit]
  refine ⟨fun h => ?_,fun ⟨⟨d,hd,hx⟩,e⟩ => hd x hx e⟩
  obtain ⟨⟨d,hd⟩,he⟩ := freeBit c x h
  refine ⟨⟨lump (fun t => ∀ z, hit t z → req x z),?_,(lump_hit _ _).mpr ?_⟩,he⟩
  · intro y hy w
    obtain ⟨t,ht,hy⟩ := (lump_hit _ _).mp hy
    have r := ht y hy
    by_cases e : x = y
    · subst y; exact h
    apply (readGroup S c y).mp _ _ (pivot_grp c y)
    by_cases k : prior x y
    · exact he y k
    have ry : req y x := by_contra fun q => k ⟨r,Or.inl q⟩
    have lt : idx x < idx y := lt_of_le_of_ne (le_of_not_gt fun q => k ⟨r,Or.inr q⟩)
      (fun q => e (idx_inj q))
    exact r _ (w x ⟨ry,Or.inr lt⟩)
  · -- Intersect all congruences hitting x to obtain the least one.
    let t : LatticeCon S := {
      r := fun a b => ∀ u : LatticeCon S, hit u x → u.r a b
      iseqv := ⟨fun _ u _ => u.refl _,fun e u hu => u.symm (e u hu),
        fun e f u hu => u.trans (e u hu) (f u hu)⟩
      inf := fun e f u hu => u.inf (e u hu) (f u hu)
      sup := fun e f u hu => u.sup (e u hu) (f u hu) }
    refine ⟨t,?_,?_⟩
    · rintro z ⟨a,ha,r⟩ u hu
      exact ⟨a,ha,r u hu⟩
    obtain ⟨a,ha,_⟩ := hd
    obtain ⟨b,hb,hm⟩ := (Set.toFinite {b : S | b < x.val}).exists_maximal ⟨a,ha⟩
    refine ⟨b,hb,?_⟩
    rintro u ⟨z,hz,r⟩
    have lt : b ⊔ z < x.val := lt_of_le_of_ne (sup_le hb.le hz.le)
      (fun eq => x.property ⟨b,z,hb,hz,eq⟩)
    have le : z ≤ b := le_sup_right.trans (hm lt le_sup_left)
    have hb' : b ≤ x.val := hb.le
    simpa only [sup_eq_left.mpr le,sup_eq_right.mpr hb'] using u.sup (u.refl b) r

def mask (c : LatticeCon A) (b : Set (J S)) : Set (J A) :=
  {g | (∃ x ∈ b, pivot c x = g) ∨ ((¬ ∃ x : J S, pivot c x = g) ∧ hit c g)}

lemma mask_eq (c : LatticeCon A) (b : Set (J S)) (x : J S) : pivot c x ∈ mask c b ↔ x ∈ b := by
  refine ⟨?_,fun e => Or.inl ⟨_,e,rfl⟩⟩
  rintro (⟨y,hy,h⟩|⟨hn,_⟩)
  · have e := unique S (h ▸ pivot_grp c y : grp S y (pivot c x)) (pivot_grp c x)
    exact e ▸ hy
  · exact (hn ⟨x,rfl⟩).elim

lemma unmask (c : LatticeCon A) (b : Set (J S)) (x : J S) (g : J A) (hg : grp S x g)
    (ne : pivot c x ≠ g) : g ∈ mask c b ↔ hit c g := by
  have n : ¬ ∃ y : J S, pivot c y = g := by
    rintro ⟨y,h⟩
    have e := unique S (h ▸ pivot_grp c y : grp S y g) hg
    subst y; contradiction
  exact ⟨fun h => h.elim (fun ⟨y,_,e⟩ => (n ⟨y,e⟩).elim) And.right,fun e => Or.inr ⟨n,e⟩⟩

lemma encode (S : Sublattice A) : Function.Injective (fun p : LatticeCon A × Set (J S) =>
    (out S p.1,mask p.1 p.2)) := by
  rintro ⟨c,b⟩ ⟨d,a⟩ h
  obtain ⟨ho,hm⟩ : out S c = out S d ∧ mask c b = mask d a := Prod.mk.inj h
  have groups (x : J S) : ∀ g, grp S x g → (hit c g ↔ hit d g) := by
    induction x using (measure (rank (A := S))).wf.induction with
    | _ x ih =>
      have prev : ∀ y, prior x y → ∀ g, grp S y g → (hit c g ↔ hit d g) :=
        fun y hy => ih y (rank_lt hy)
      have ef : forced c x = forced d x := by
        funext g; apply propext
        unfold forced
        exact or_congr Iff.rfl (exists_congr fun y => and_congr_right fun hy =>
          exists_congr fun f => and_congr_right fun hf => and_congr (not_congr (prev y hy f hf)) Iff.rfl)
      have ep : pivot c x = pivot d x := by unfold pivot; rw [ef]
      intro g hg
      by_cases e : pivot c x = g
      · have e' := ep.symm.trans e
        exact (show hit c g ↔ hit c (pivot c x) by rw [e]).trans ((recover c x).trans
          ((and_congr (by rw [ho]) (forall_congr' fun y => imp_congr_right fun hy => by
            rw [readGroup,readGroup]; exact forall_congr' fun f => imp_congr_right (prev y hy f))).trans
              ((recover d x).symm.trans (by rw [e']))))
      · rw [← unmask c b x g hg e,← unmask d a x g hg (ep ▸ e),hm]
  have e : c = d := by
    apply extC
    intro g
    by_cases w : ∃ x : J S, grp S x g
    · obtain ⟨x,hx⟩ := w; exact groups x g hx
    have off (u : LatticeCon A) (v : Set (J S)) : g ∈ mask u v ↔ hit u g := by
      have no : ∀ y : J S, pivot u y ≠ g := fun y h => w ⟨y,h ▸ pivot_grp u y⟩
      simp [mask,no]
    rw [← off c b,← off d a,hm]
  subst d
  congr 1
  ext x
  rw [← mask_eq c b x,← mask_eq c a x,hm]

lemma finiteC (A : Type*) [Lattice A] [Finite A] : Finite (LatticeCon A) :=
  Finite.of_injective (fun c : LatticeCon A => {x | hit c x}) fun _ _ e =>
    extC fun x => Set.ext_iff.mp e x

lemma splitCard (A : Type*) [Lattice A] [Finite A] :
    Nat.card {x : A // JoinReducible x} + Nat.card (J A) = Nat.card A := by
  rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl JoinReducible)

lemma sets (B : Type*) [Finite B] : Nat.card (Set B) = 2 ^ Nat.card B := by
  let _ := Fintype.ofFinite B
  simp [Nat.card_eq_fintype_card,Fintype.card_set]

lemma bound (S : Sublattice A) (hS : (S : Set A).Nonempty) :
    cd A * 2 ^ (Nat.card {x : A // JoinReducible x} - Nat.card {x : S // JoinReducible x}) ≤ cd S := by
  let _ := finiteC S
  let _ := finiteC A
  have h := Nat.card_le_card_of_injective _ (encode S)
  rw [Nat.card_prod,Nat.card_prod,sets,sets] at h
  have hq : (numCon A : ℚ) * 2 ^ Nat.card (J S) ≤ numCon S * 2 ^ Nat.card (J A) := by
    unfold numCon; exact_mod_cast h
  have jr : Nat.card {x : S // JoinReducible x} ≤ Nat.card {x : A // JoinReducible x} :=
    Nat.card_le_card_of_injective (fun x => ⟨x.val.val, joinReducible_of_sublattice x.property⟩)
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun v : {x : A // JoinReducible x} => v.val) e)))
  let _ : Nonempty S := hS.to_subtype
  let _ : Nonempty A := ⟨hS.choose⟩
  have ps : 0 < Nat.card S := Nat.card_pos
  have pa : 0 < Nat.card A := Nat.card_pos
  unfold cd
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < 2 ^ Nat.card (J A) by positivity)
  simp only [mul_assoc,← pow_add]
  have e : Nat.card {x : A // JoinReducible x} - Nat.card {x : S // JoinReducible x} +
      (Nat.card S - 1 + Nat.card (J A)) = Nat.card (J S) + (Nat.card A - 1) := by
    have := splitCard A; have := splitCard S; omega
  rw [add_assoc,e,pow_add,add_comm (Nat.card A - 1),pow_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

def flip (c : LatticeCon A) : LatticeCon Aᵒᵈ where
  toSetoid := c.toSetoid
  inf := c.sup
  sup := c.inf

lemma dual (A : Type*) [Lattice A] : cd Aᵒᵈ = cd A := by
  have e : LatticeCon Aᵒᵈ ≃ LatticeCon A := ⟨flip,flip,fun _ => rfl,fun _ => rfl⟩
  unfold cd numCon
  rw [Nat.card_congr e]
  rfl
end Sharp

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) :
    cd L * 2 ^ max (Nat.card {x : L // JoinReducible x} - Nat.card {x : S // JoinReducible x}) (Nat.card {x : L // MeetReducible x} - Nat.card {x : S // MeetReducible x}) ≤ cd S := by
  have j := Sharp.bound S hS
  let T : Sublattice Lᵒᵈ := { carrier := (S : Set L), supClosed' := S.infClosed', infClosed' := S.supClosed' }
  have m := Sharp.bound T hS
  rw [Sharp.dual] at m
  generalize hj : Nat.card {x : L // JoinReducible x} - Nat.card {x : S // JoinReducible x} = a at *
  rcases le_total a (Nat.card {x : L // MeetReducible x} - Nat.card {x : S // MeetReducible x}) with h|h
  · rw [max_eq_right h]
    exact m.trans_eq (Sharp.dual S)
  · rw [max_eq_left h]; exact j
