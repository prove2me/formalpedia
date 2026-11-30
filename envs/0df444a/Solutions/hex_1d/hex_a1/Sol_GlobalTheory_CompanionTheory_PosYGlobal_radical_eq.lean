-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PosYGlobal.radical_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:02:53.951573+00:00
-- url     : https://prove2.me/submissions/8014133f-0abf-449e-a28c-fd6aca293e27

import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem aux_conj_conj (a : E) : conjE E (conjE E a) = a := by
  show IsCMField.complexConj E (IsCMField.complexConj E a) = a
  exact IsCMField.complexConj_apply_apply E a

theorem aux_mem_perpD (d : GL (Fin n) E) (B : Submodule E (Fin n → E)) (y : Fin n → E) :
    y ∈ perpD (conjE E) d B ↔ ∀ x ∈ B, bform d x y = 0 := by
  unfold perpD img
  rw [Submodule.mem_map]
  have h1 : ∀ w : Fin n → E, d.val *ᵥ ((d⁻¹ : GL (Fin n) E).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have h2 : ∀ w : Fin n → E, (d⁻¹ : GL (Fin n) E).val *ᵥ (d.val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  constructor
  · rintro ⟨z, hz, rfl⟩ x hx
    rw [Matrix.toLin'_apply]
    unfold bform
    rw [h2]
    exact hz x hx
  · intro h
    refine ⟨(d⁻¹ : GL (Fin n) E).val *ᵥ y, fun x hx => h x hx, ?_⟩
    rw [Matrix.toLin'_apply, h1]

noncomputable abbrev aux_st (M : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E := (M.map (conjE E))ᵀ

theorem aux_st_mul (A B : Matrix (Fin n) (Fin n) E) : aux_st (A * B) = aux_st B * aux_st A := by
  unfold aux_st
  rw [Matrix.map_mul, Matrix.transpose_mul]

theorem aux_st_st (A : Matrix (Fin n) (Fin n) E) : aux_st (aux_st A) = A := by
  ext i j
  simp [aux_st, aux_conj_conj]

theorem aux_st_one : aux_st (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  unfold aux_st
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]

theorem aux_nrm_val (d : GL (Fin n) E) : (nrm d).val = d.val * aux_st (d⁻¹ : GL (Fin n) E).val := rfl

theorem aux_dot (M : Matrix (Fin n) (Fin n) E) (x w : Fin n → E) :
    (fun i => conjE E ((M *ᵥ x) i)) ⬝ᵥ w = (fun i => conjE E (x i)) ⬝ᵥ (aux_st M *ᵥ w) := by
  have e : (fun i => conjE E ((M *ᵥ x) i)) = (M.map (conjE E)) *ᵥ (fun i => conjE E (x i)) := by
    funext i
    exact RingHom.map_mulVec (conjE E) M x i
  rw [e, Matrix.dotProduct_mulVec]
  unfold aux_st
  rw [Matrix.vecMul_transpose]

theorem aux_bform (d : GL (Fin n) E) (x v : Fin n → E) :
    bform d x v = (fun i => conjE E (x i)) ⬝ᵥ ((d⁻¹ : GL (Fin n) E).val *ᵥ v) := rfl

theorem aux_inv_st (d : GL (Fin n) E) : aux_st d.val * aux_st (d⁻¹ : GL (Fin n) E).val = 1 ∧
    aux_st (d⁻¹ : GL (Fin n) E).val * aux_st d.val = 1 := by
  constructor
  · rw [← aux_st_mul, Units.inv_mul, aux_st_one]
  · rw [← aux_st_mul, Units.mul_inv, aux_st_one]

theorem aux_nrm_nrm (d : GL (Fin n) E) (x v : Fin n → E) :
    bform d ((nrm d).val *ᵥ x) ((nrm d).val *ᵥ v) = bform d x v := by
  rw [aux_bform, aux_bform, aux_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have key : aux_st (nrm d).val * ((d⁻¹ : GL (Fin n) E).val * (nrm d).val) = (d⁻¹ : GL (Fin n) E).val := by
    rw [aux_nrm_val, aux_st_mul, aux_st_st]
    rw [← Matrix.mul_assoc (d⁻¹ : GL (Fin n) E).val d.val, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      (aux_inv_st d).1, Matrix.mul_one]
  rw [Matrix.mul_assoc, key]

theorem aux_symm (d : GL (Fin n) E) (x v : Fin n → E) :
    conjE E (bform d x v) = bform d v ((nrm d).val *ᵥ x) := by
  have e1 : conjE E (bform d x v) = (fun i => conjE E (((d⁻¹ : GL (Fin n) E).val *ᵥ v) i)) ⬝ᵥ x := by
    unfold bform dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, aux_conj_conj, mul_comm]
  rw [e1, aux_dot, aux_bform, Matrix.mulVec_mulVec, aux_nrm_val,
    ← Matrix.mul_assoc (d⁻¹ : GL (Fin n) E).val d.val, Units.inv_mul, Matrix.one_mul]

theorem aux_perpD_anti (d : GL (Fin n) E) {A B : Submodule E (Fin n → E)} (h : A ≤ B) :
    perpD (conjE E) d B ≤ perpD (conjE E) d A := by
  intro y hy
  rw [aux_mem_perpD] at hy ⊢
  exact fun x hx => hy x (h hx)

theorem aux_stb_mem {d : GL (Fin n) E} {B : Submodule E (Fin n → E)} (hB : Stb d B) :
    (∀ x ∈ B, (nrm d).val *ᵥ x ∈ B) ∧ (∀ y ∈ B, ∃ x ∈ B, (nrm d).val *ᵥ x = y) := by
  have h : B.map (Matrix.toLin' (nrm d).val) = B := hB
  constructor
  · intro x hx
    have : Matrix.toLin' (nrm d).val x ∈ B.map (Matrix.toLin' (nrm d).val) := Submodule.mem_map_of_mem hx
    rw [h, Matrix.toLin'_apply] at this
    exact this
  · intro y hy
    rw [← h, Submodule.mem_map] at hy
    obtain ⟨x, hx, e⟩ := hy
    exact ⟨x, hx, by rwa [Matrix.toLin'_apply] at e⟩

theorem aux_stb_of {d : GL (Fin n) E} {B : Submodule E (Fin n → E)}
    (h1 : ∀ x ∈ B, (nrm d).val *ᵥ x ∈ B) (h2 : ∀ y ∈ B, ∃ x ∈ B, (nrm d).val *ᵥ x = y) : Stb d B := by
  show B.map (Matrix.toLin' (nrm d).val) = B
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [Matrix.toLin'_apply]; exact h1 x hx
  · intro y hy
    obtain ⟨x, hx, e⟩ := h2 y hy
    exact ⟨x, hx, by rw [Matrix.toLin'_apply]; exact e⟩

theorem aux_inj (d : GL (Fin n) E) : Function.Injective (Matrix.toLin' (nrm d).val) := by
  intro a b h
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
  have := congrArg (fun w => ((nrm d)⁻¹ : GL (Fin n) E).val *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using this

theorem aux_stb_inf {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : Stb d A) (hB : Stb d B) : Stb d (A ⊓ B) := by
  show (A ⊓ B).map (Matrix.toLin' (nrm d).val) = A ⊓ B
  rw [Submodule.map_inf _ (aux_inj d)]
  have ha : A.map (Matrix.toLin' (nrm d).val) = A := hA
  have hb : B.map (Matrix.toLin' (nrm d).val) = B := hB
  rw [ha, hb]

theorem aux_stb_sup {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : Stb d A) (hB : Stb d B) : Stb d (A ⊔ B) := by
  show (A ⊔ B).map (Matrix.toLin' (nrm d).val) = A ⊔ B
  rw [Submodule.map_sup]
  have ha : A.map (Matrix.toLin' (nrm d).val) = A := hA
  have hb : B.map (Matrix.toLin' (nrm d).val) = B := hB
  rw [ha, hb]

theorem aux_stb_perpD {d : GL (Fin n) E} {B : Submodule E (Fin n → E)} (hB : Stb d B) : Stb d (perpD (conjE E) d B) := by
  refine aux_stb_of (fun y hy => ?_) (fun y hy => ?_)
  · rw [aux_mem_perpD] at hy ⊢
    intro x hx
    obtain ⟨x0, hx0, rfl⟩ := (aux_stb_mem hB).2 x hx
    rw [aux_nrm_nrm]; exact hy x0 hx0
  · have e : (nrm d).val *ᵥ (((nrm d)⁻¹ : GL (Fin n) E).val *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    refine ⟨_, ?_, e⟩
    rw [aux_mem_perpD] at hy ⊢
    intro x hx
    rw [← aux_nrm_nrm d, e]
    exact hy _ ((aux_stb_mem hB).1 x hx)

theorem aux_flip {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hB : Stb d B)
    (h : A ≤ perpD (conjE E) d B) : B ≤ perpD (conjE E) d A := by
  intro b hb
  rw [aux_mem_perpD]
  intro a ha
  obtain ⟨b0, hb0, rfl⟩ := (aux_stb_mem hB).2 b hb
  rw [← aux_symm]
  have := (aux_mem_perpD d B a).mp (h ha) b0 hb0
  rw [this, map_zero]

theorem aux_perpD_sup (d : GL (Fin n) E) (A B : Submodule E (Fin n → E)) {y : Fin n → E}
    (ha : y ∈ perpD (conjE E) d A) (hb : y ∈ perpD (conjE E) d B) : y ∈ perpD (conjE E) d (A ⊔ B) := by
  rw [aux_mem_perpD] at ha hb ⊢
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have : bform d (u + v) y = bform d u y + bform d v y := by
    unfold bform
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, map_add, add_mul])
  rw [this, ha u hu, hb v hv, add_zero]

theorem aux_iso_of_le {d : GL (Fin n) E} {W W' : Submodule E (Fin n → E)} (hW : IsoStab d W) (hs : Stb d W') (h : W' ≤ W) :
    IsoStab d W' := ⟨hs, h.trans (hW.2.trans (aux_perpD_anti d h))⟩

theorem aux_iso_sup {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : IsoStab d A) (hB : IsoStab d B)
    (h : A ≤ perpD (conjE E) d B) : IsoStab d (A ⊔ B) := by
  have hBA := aux_flip (A := A) hB.1 h
  refine ⟨aux_stb_sup hA.1 hB.1, sup_le ?_ ?_⟩
  · intro y hy
    exact aux_perpD_sup d A B (hA.2 hy) (h hy)
  · intro y hy
    exact aux_perpD_sup d A B (hBA hy) (hB.2 hy)

section Poset
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}

theorem aux_orth_of_comp (hiso : ∀ e, IsoStab d (Wof e)) (hmono : ∀ e e', SLe e e' → Wof e ≤ Wof e')
    {e f : Fin m → SignType} (h : Comp e f) : Wof e ≤ perpD (conjE E) d (Wof f) := by
  have h1 : SLe e (sJoin e f) := by
    intro i hi
    unfold sJoin
    rw [if_neg hi]
    by_cases hf : f i = 0
    · rw [if_pos (Or.inl hf)]
    · rw [if_pos (Or.inr (h i hi hf).symm)]
  have h2 : SLe f (sJoin e f) := by
    intro i hi
    unfold sJoin
    by_cases he : e i = 0
    · rw [if_pos he]
    · rw [if_neg he, if_pos (Or.inr (h i he hi).symm)]
      exact h i he hi
  exact (hmono _ _ h1).trans (((hiso _).2).trans (aux_perpD_anti d (hmono _ _ h2)))

theorem aux_le_of_Wof (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') {e g : Fin m → SignType} (h : Wof e ≤ Wof g) : SLe e g := by
  have h1 : Wof (sMeet e g) = Wof e := by rw [hmeet]; exact inf_eq_left.mpr h
  have h2 : sMeet e g = e := (hu (Wof e) (hiso e)).unique h1 rfl
  intro i hi
  have h3 := congrFun h2 i
  unfold sMeet at h3
  by_cases heg : e i = g i
  · exact heg.symm
  · rw [if_neg heg] at h3
    exact absurd h3.symm hi

theorem aux_comp_of_orth (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') {e f : Fin m → SignType}
    (h : Wof e ≤ perpD (conjE E) d (Wof f)) : Comp e f := by
  obtain ⟨g, hg, -⟩ := hu _ (aux_iso_sup (hiso e) (hiso f) h)
  have h1 : SLe e g := aux_le_of_Wof hiso hu hmeet (by rw [hg]; exact le_sup_left)
  have h2 : SLe f g := aux_le_of_Wof hiso hu hmeet (by rw [hg]; exact le_sup_right)
  intro i hi hj
  rw [← h1 i hi, ← h2 i hj]

theorem aux_radical (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') (hmono : ∀ e e', SLe e e' → Wof e ≤ Wof e')
    (e e' : Fin m → SignType) :
    (Wof e ⊔ Wof e') ⊓ perpD (conjE E) d (Wof e ⊔ Wof e') = Wof (sJoin e e') := by
  set S := Wof e ⊔ Wof e' with hS
  have hSst : Stb d S := aux_stb_sup (hiso e).1 (hiso e').1
  have hRiso : IsoStab d (S ⊓ perpD (conjE E) d S) :=
    ⟨aux_stb_inf hSst (aux_stb_perpD hSst), inf_le_right.trans (aux_perpD_anti d inf_le_left)⟩
  obtain ⟨r, hr, -⟩ := hu _ hRiso
  set a : Fin m → SignType := fun i => if e' i = 0 ∨ e' i = e i then e i else 0 with ha
  set b : Fin m → SignType := fun i => if e i = 0 ∨ e i = e' i then e' i else 0 with hb
  have hae : SLe a e := by
    intro i hi
    simp only [ha] at hi ⊢
    split_ifs at hi ⊢
    · rfl
    · exact absurd rfl hi
  have hbe : SLe b e' := by
    intro i hi
    simp only [hb] at hi ⊢
    split_ifs at hi ⊢
    · rfl
    · exact absurd rfl hi
  have hab : Comp a b := by
    intro i hi hj
    simp only [ha, hb] at hi hj ⊢
    by_cases h1 : e' i = 0 ∨ e' i = e i
    · by_cases h2 : e i = 0 ∨ e i = e' i
      · rw [if_pos h1, if_pos h2]
        rw [if_pos h1] at hi
        rw [if_pos h2] at hj
        rcases h2 with h2 | h2
        · exact absurd h2 hi
        · exact h2
      · rw [if_neg h2] at hj; exact absurd rfl hj
    · rw [if_neg h1] at hi; exact absurd rfl hi
  have haj : SLe a (sJoin e e') := by
    intro i hi
    simp only [ha] at hi ⊢
    by_cases h1 : e' i = 0 ∨ e' i = e i
    · rw [if_pos h1] at hi ⊢
      unfold sJoin
      rw [if_neg hi, if_pos h1]
    · rw [if_neg h1] at hi; exact absurd rfl hi
  have hbj : SLe b (sJoin e e') := by
    intro i hi
    simp only [hb] at hi ⊢
    by_cases h2 : e i = 0 ∨ e i = e' i
    · rw [if_pos h2] at hi ⊢
      unfold sJoin
      by_cases he : e i = 0
      · rw [if_pos he]
      · have h2' : e i = e' i := h2.resolve_left he
        rw [if_neg he, if_pos (Or.inr h2'.symm)]
        exact h2'
    · rw [if_neg h2] at hi; exact absurd rfl hi
  have hjab : Wof (sJoin e e') = Wof a ⊔ Wof b := by
    apply le_antisymm
    · obtain ⟨g, hg, -⟩ := hu _ (aux_iso_sup (hiso a) (hiso b) (aux_orth_of_comp hiso hmono hab))
      rw [← hg]
      refine hmono _ _ (fun i hi => ?_)
      have g1 : SLe a g := aux_le_of_Wof hiso hu hmeet (by rw [hg]; exact le_sup_left)
      have g2 : SLe b g := aux_le_of_Wof hiso hu hmeet (by rw [hg]; exact le_sup_right)
      unfold sJoin at hi ⊢
      by_cases he : e i = 0
      · rw [if_pos he] at hi ⊢
        have hbi : b i = e' i := by simp only [hb]; rw [if_pos (Or.inl he)]
        rw [← hbi] at hi ⊢
        exact g2 i hi
      · rw [if_neg he] at hi ⊢
        by_cases h1 : e' i = 0 ∨ e' i = e i
        · rw [if_pos h1] at hi ⊢
          have hai : a i = e i := by simp only [ha]; rw [if_pos h1]
          rw [← hai] at hi ⊢
          exact g1 i hi
        · rw [if_neg h1] at hi; exact absurd rfl hi
    · exact sup_le (hmono _ _ haj) (hmono _ _ hbj)
  have hjS : Wof (sJoin e e') ≤ S := by
    rw [hjab]; exact sup_le_sup (hmono _ _ hae) (hmono _ _ hbe)
  have hc1 : Comp (sJoin e e') e := by
    intro i hi hj
    unfold sJoin at hi ⊢
    rw [if_neg hj] at hi ⊢
    by_cases h1 : e' i = 0 ∨ e' i = e i
    · rw [if_pos h1]
    · rw [if_neg h1] at hi; exact absurd rfl hi
  have hc2 : Comp (sJoin e e') e' := by
    intro i hi hj
    unfold sJoin at hi ⊢
    by_cases he : e i = 0
    · rw [if_pos he]
    · rw [if_neg he] at hi ⊢
      by_cases h1 : e' i = 0 ∨ e' i = e i
      · rw [if_pos h1]; exact (h1.resolve_left hj).symm
      · rw [if_neg h1] at hi; exact absurd rfl hi
  have hjR : Wof (sJoin e e') ≤ S ⊓ perpD (conjE E) d S := by
    refine le_inf hjS (fun y hy => ?_)
    exact aux_perpD_sup d _ _ (aux_orth_of_comp hiso hmono hc1 hy) (aux_orth_of_comp hiso hmono hc2 hy)
  have hjr : SLe (sJoin e e') r := aux_le_of_Wof hiso hu hmeet (by rw [hr]; exact hjR)
  have hre : Comp r e := aux_comp_of_orth hiso hu hmeet
    (by rw [hr]; exact inf_le_right.trans (aux_perpD_anti d le_sup_left))
  have hre' : Comp r e' := aux_comp_of_orth hiso hu hmeet
    (by rw [hr]; exact inf_le_right.trans (aux_perpD_anti d le_sup_right))
  have key : r = sJoin e e' := by
    funext i
    by_cases hj : sJoin e e' i = 0
    swap
    · exact hjr i hj
    rw [hj]
    by_contra hri
    by_cases h00 : e i = 0 ∧ e' i = 0
    · set p : Fin m → SignType := fun k => if k = i then -(r i) else 0 with hp
      have hpe : ∀ f : Fin m → SignType, f i = 0 → Comp p f := by
        intro f hf k hk hfk
        simp only [hp] at hk
        by_cases hki : k = i
        · subst hki; exact absurd hf hfk
        · rw [if_neg hki] at hk; exact absurd rfl hk
      have hp1 : Wof p ≤ perpD (conjE E) d S := fun y hy =>
        aux_perpD_sup d _ _ (aux_orth_of_comp hiso hmono (hpe e h00.1) hy)
          (aux_orth_of_comp hiso hmono (hpe e' h00.2) hy)
      have hSp : S ≤ perpD (conjE E) d (Wof p) := aux_flip hSst hp1
      have hrp : Comp r p := aux_comp_of_orth hiso hu hmeet (by rw [hr]; exact inf_le_left.trans hSp)
      have hpi : p i = -(r i) := by simp [hp]
      have hne : -(r i) ≠ 0 := by
        revert hri; cases r i <;> decide
      have := hrp i hri (by rw [hpi]; exact hne)
      rw [hpi] at this
      revert this hri; cases r i <;> decide
    · unfold sJoin at hj
      by_cases he : e i = 0
      · rw [if_pos he] at hj
        exact h00 ⟨he, hj⟩
      · rw [if_neg he] at hj
        by_cases h1 : e' i = 0 ∨ e' i = e i
        · rw [if_pos h1] at hj; exact he hj
        · have h1' := not_or.mp h1
          have x1 := hre i hri he
          have x2 := hre' i hri h1'.1
          exact h1'.2 (x2.symm.trans x1)
  rw [← hr, key]
end Poset
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}
theorem _root_.solution (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') (hmono : ∀ e e', SLe e e' → Wof e ≤ Wof e')
    (e e' : Fin m → SignType) :
    (Wof e ⊔ Wof e') ⊓ perpD (conjE E) d (Wof e ⊔ Wof e') = Wof (sJoin e e')  := by
  exact aux_radical hiso hu hmeet hmono e e'

