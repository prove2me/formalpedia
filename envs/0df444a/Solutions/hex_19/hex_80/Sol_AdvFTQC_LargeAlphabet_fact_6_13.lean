-- Prove2me | solution 1 for AdvFTQC.LargeAlphabet.fact_6_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:43:38.311283+00:00
-- url     : https://prove2.me/submissions/698290a0-c8e3-4fb9-801e-bf9dce3780cf

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix
open AdvFTQC.LargeAlphabet

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def permMat {X : Type} [Fintype X] [DecidableEq X] (φ : (X → F) → (X → F)) : Op F X :=
  Matrix.of fun y x => if y = φ x then 1 else 0

lemma sandwich_permMat {X : Type} [Fintype X] [DecidableEq X] (φ ψ : (X → F) → (X → F))
    (h : ∀ a b, a = φ b ↔ b = ψ a) (ρ : Op F X) :
    sandwich (permMat φ) (permMat φ)ᴴ ρ = Matrix.of fun a a' => ρ (ψ a) (ψ a') := by
  ext a a'
  simp only [sandwich, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, permMat,
    Matrix.of_apply, h, Matrix.of_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]

lemma placeSup_permMat {X N : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]
    (e : X ↪ N) (φ ψ : (X → F) → (X → F)) (h : ∀ a b, a = φ b ↔ b = ψ a)
    (Ψ : (N → F) → (N → F))
    (hΨ : ∀ x y : N → F, (x ∘ e = ψ (y ∘ e) ∧ ∀ v, v ∉ Set.range e → y v = x v) ↔ x = Ψ y)
    (ρ : Op F N) :
    placeSup e (sandwich (permMat φ) (permMat φ)ᴴ) ρ = Matrix.of fun y y' => ρ (Ψ y) (Ψ y') := by
  ext y y'
  have hl : ∀ a a' b b', liouville (sandwich (permMat φ) (permMat φ)ᴴ) (a, a') (b, b') =
      if b = ψ a ∧ b' = ψ a' then 1 else 0 := by
    intro a a' b b'
    simp only [liouville, sandwich_permMat φ ψ h, Matrix.of_apply, Matrix.single_apply]
  simp only [placeSup, ofLiouville, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hl]
  have key : ∀ x x' : N → F, ((if x ∘ e = ψ (y ∘ e) ∧ x' ∘ e = ψ (y' ∘ e) then (1:ℂ) else 0) *
      (if ∀ v, v ∉ Set.range e → y v = x v ∧ y' v = x' v then 1 else 0)) =
      if x = Ψ y ∧ x' = Ψ y' then 1 else 0 := by
    intro x x'
    rw [ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    rw [← hΨ x y, ← hΨ x' y']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun v hv => (h3 v hv).1⟩, ⟨h2, fun v hv => (h3 v hv).2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, fun v hv => ⟨h3 v hv, h4 v hv⟩⟩
  simp_rw [key]
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma gateCCX_eq (a : F) : gateCCX a = permMat (fun x : Fin 3 → F => ![x 0, x 1, a * x 0 * x 1 + x 2]) := by
  ext y x
  simp only [gateCCX, permMat, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  simp [funext_iff, Fin.forall_fin_succ]

lemma gateX_eq (a : F) : gateX a = permMat (fun x : Unit → F => fun _ => x () + a) := by
  ext y x
  simp only [gateX, permMat, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff]
  exact ⟨fun h _ => h, fun h => h ()⟩

noncomputable def ccxΨ {N : Type} [DecidableEq N] (a : F) (e : Fin 3 ↪ N) (y : N → F) : N → F :=
  Function.update y (e 2) (y (e 2) - a * y (e 0) * y (e 1))

noncomputable def xΨ {N : Type} [DecidableEq N] (a : F) (v : N) (y : N → F) : N → F :=
  Function.update y v (y v - a)

lemma sup_ccx {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) (a : F) (e : Fin 3 ↪ N)
    (ρ : Op F N) :
    (Gate.ccx a e : Gate F N M).sup ζ ρ = Matrix.of fun y y' => ρ (ccxΨ a e y) (ccxΨ a e y') := by
  show placeSup e (sandwich (gateCCX a) (gateCCX a)ᴴ) ρ = _
  rw [gateCCX_eq]
  apply placeSup_permMat e _ (fun z : Fin 3 → F => ![z 0, z 1, z 2 - a * z 0 * z 1])
  · intro p q
    simp only [funext_iff, Fin.forall_fin_succ]
    simp
    constructor
    · rintro ⟨h0, h1, h2⟩; refine ⟨h0.symm, h1.symm, ?_⟩; rw [h2, h0, h1]; ring
    · rintro ⟨h0, h1, h2⟩; refine ⟨h0.symm, h1.symm, ?_⟩; rw [h2, h0, h1]; ring
  · intro x y
    have he : ∀ i j : Fin 3, e i = e j ↔ i = j := fun i j => e.injective.eq_iff
    constructor
    · rintro ⟨h1, h2⟩
      funext v
      by_cases hv : v ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hv
        have := congrFun h1 i
        fin_cases i <;> simp_all [ccxΨ, Function.update_apply, he]
      · simp only [ccxΨ, Function.update_apply]
        rw [if_neg (fun h => hv ⟨2, h.symm⟩)]
        exact (h2 v hv).symm
    · rintro rfl
      refine ⟨?_, ?_⟩
      · funext i
        fin_cases i <;> simp [ccxΨ, Function.update_apply, he]
      · intro v hv
        simp only [ccxΨ, Function.update_apply]
        rw [if_neg (fun h => hv ⟨2, h.symm⟩)]

lemma sup_pauliX {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) (a : F) (v : N)
    (ρ : Op F N) :
    (Gate.pauliX a v : Gate F N M).sup ζ ρ = Matrix.of fun y y' => ρ (xΨ a v y) (xΨ a v y') := by
  show placeSup (unitEmb v) (sandwich (gateX a) (gateX a)ᴴ) ρ = _
  rw [gateX_eq]
  apply placeSup_permMat (unitEmb v) _ (fun z : Unit → F => fun _ => z () - a)
  · intro p q
    simp only [funext_iff]
    constructor
    · intro h u; simp [h u]
    · intro h u; simp [h u]
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      funext w
      by_cases hw : w = v
      · subst hw
        have := congrFun h1 ()
        simp [xΨ, unitEmb] at this ⊢; exact this
      · have : w ∉ Set.range (unitEmb v) := by
          rintro ⟨_, h⟩; exact hw h.symm
        simp [xΨ, Function.update_apply, hw, (h2 w this).symm]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · funext u; show Function.update y v (y v - a) v = y v - a; simp
      · intro w hw
        have : w ≠ v := fun h => hw ⟨(), h.symm⟩
        simp [xΨ, Function.update_apply, this]

lemma gateCX_eq (a : F) : gateCX a = permMat (fun x : Fin 2 → F => ![x 0, a * x 0 + x 1]) := by
  ext y x
  simp only [gateCX, permMat, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  simp [funext_iff, Fin.forall_fin_succ]

lemma sandwich_gateCX (a : F) (ρ : Op F (Fin 2)) :
    sandwich (gateCX a) (gateCX a)ᴴ ρ =
      Matrix.of fun z z' => ρ ![z 0, z 1 - a * z 0] ![z' 0, z' 1 - a * z' 0] := by
  rw [gateCX_eq]
  apply sandwich_permMat
  intro p q
  simp only [funext_iff, Fin.forall_fin_succ]
  simp
  constructor
  · rintro ⟨h0, h1⟩; refine ⟨h0.symm, ?_⟩; rw [h1, h0]; ring
  · rintro ⟨h0, h1⟩; refine ⟨h0.symm, ?_⟩; rw [h1, h0]; ring

lemma sandwich_gateCCX (a : F) (ρ : Op F (Fin 3)) :
    sandwich (gateCCX a) (gateCCX a)ᴴ ρ =
      Matrix.of fun z z' => ρ ![z 0, z 1, z 2 - a * z 0 * z 1]
        ![z' 0, z' 1, z' 2 - a * z' 0 * z' 1] := by
  rw [gateCCX_eq]
  apply sandwich_permMat
  intro p q
  simp only [funext_iff, Fin.forall_fin_succ]
  simp
  constructor
  · rintro ⟨h0, h1, h2⟩; refine ⟨h0.symm, h1.symm, ?_⟩; rw [h2, h0, h1]; ring
  · rintro ⟨h0, h1, h2⟩; refine ⟨h0.symm, h1.symm, ?_⟩; rw [h2, h0, h1]; ring

lemma notin_range_23 (v : Fin 3) : v ∉ Set.range (Fin.castLEEmb (by norm_num : 2 ≤ 3)) ↔ v = 2 := by
  fin_cases v <;> simp [Set.mem_range, Fin.ext_iff]

lemma notin_range_35 (v : Fin 5) :
    v ∉ Set.range (Fin.castLEEmb (by norm_num : 3 ≤ 5)) ↔ v = 3 ∨ v = 4 := by
  fin_cases v <;> simp [Set.mem_range, Fin.ext_iff]

def e1 : Fin 3 ↪ Fin 3 := ⟨![0, 2, 1], by decide⟩

theorem part1 (a : F) (ρ : Op F (Fin 2)) :
    gateSeqSup ([Gate.pauliX a 2, Gate.ccx 1 e1, Gate.pauliX (-a) 2] : List (Gate F (Fin 3) Empty))
        (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
      embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCX a) (gateCX a)ᴴ ρ) := by
  simp only [gateSeqSup, List.foldl, LinearMap.comp_apply, LinearMap.id_apply, sup_pauliX, sup_ccx]
  rw [sandwich_gateCX]
  ext y y'
  simp only [embedZero, Matrix.of_apply, notin_range_23, forall_eq]
  have hz : ∀ w : Fin 3 → F, xΨ a 2 (ccxΨ 1 e1 (xΨ (-a) 2 w)) = ![w 0, w 1 - w 0 * (w 2 + a), w 2] := by
    intro w; funext i
    fin_cases i <;> simp [xΨ, ccxΨ, e1, Function.update_apply] <;> ring
  rw [hz, hz]
  by_cases h : y 2 = 0 ∧ y' 2 = 0
  · obtain ⟨h1, h2⟩ := h
    rw [if_pos (by simp [h1, h2]), if_pos ⟨h1, h2⟩]
    congr 2 <;> funext i <;> fin_cases i <;> simp [h1, h2] <;> ring
  · rw [if_neg, if_neg] <;> simpa using h

def eA : Fin 3 ↪ Fin 5 := ⟨![0, 3, 4], by decide⟩
def eB : Fin 3 ↪ Fin 5 := ⟨![4, 1, 2], by decide⟩

theorem part2 (a : F) (ρ : Op F (Fin 3)) :
    gateSeqSup ([Gate.pauliX a 3, Gate.ccx 1 eA, Gate.ccx 1 eB, Gate.ccx (-1) eA,
        Gate.pauliX (-a) 3] : List (Gate F (Fin 5) Empty))
        (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
      embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCCX a) (gateCCX a)ᴴ ρ) := by
  simp only [gateSeqSup, List.foldl, LinearMap.comp_apply, LinearMap.id_apply, sup_pauliX, sup_ccx]
  rw [sandwich_gateCCX]
  ext y y'
  simp only [embedZero, Matrix.of_apply, notin_range_35]
  have hz : ∀ w : Fin 5 → F,
      xΨ a 3 (ccxΨ 1 eA (ccxΨ 1 eB (ccxΨ (-1) eA (xΨ (-a) 3 w)))) =
        ![w 0, w 1, w 2 - (w 4 + w 0 * (w 3 + a)) * w 1, w 3, w 4] := by
    intro w; funext i
    fin_cases i <;> simp [xΨ, ccxΨ, eA, eB, Function.update_apply] <;> ring
  rw [hz, hz]
  have hc : ∀ z z' : Fin 5 → F, (∀ v : Fin 5, v = 3 ∨ v = 4 → z v = 0 ∧ z' v = 0) ↔
      (z 3 = 0 ∧ z' 3 = 0) ∧ (z 4 = 0 ∧ z' 4 = 0) := by
    intro z z'
    constructor
    · intro h; exact ⟨h 3 (Or.inl rfl), h 4 (Or.inr rfl)⟩
    · rintro ⟨h3, h4⟩ v (rfl | rfl)
      · exact h3
      · exact h4
  simp only [hc]
  by_cases h : (y 3 = 0 ∧ y' 3 = 0) ∧ (y 4 = 0 ∧ y' 4 = 0)
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [if_pos (by simp [h1, h2, h3, h4]), if_pos ⟨⟨h1, h2⟩, h3, h4⟩]
    congr 2 <;> funext i <;> fin_cases i <;> simp [h1, h2, h3, h4] <;> ring_nf <;> simp
  · rw [if_neg, if_neg] <;> simpa using h

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (∃ gs : List (Gate F (Fin 3) Empty),
      (∃ (e : Fin 3 ↪ Fin 3) (v₁ v₂ : Fin 3) (b₁ b₂ : F),
        gs.Perm [Gate.ccx 1 e, Gate.pauliX b₁ v₁, Gate.pauliX b₂ v₂]) ∧
      ∀ ρ : Op F (Fin 2),
        gateSeqSup gs (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
          embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCX a) (gateCX a)ᴴ ρ)) ∧
    (∃ gs : List (Gate F (Fin 5) Empty),
      (∃ (e₁ e₂ e₃ : Fin 3 ↪ Fin 5) (v₁ v₂ : Fin 5) (b₁ b₂ : F),
        gs.Perm [Gate.ccx 1 e₁, Gate.ccx 1 e₂, Gate.ccx (-1) e₃, Gate.pauliX b₁ v₁,
          Gate.pauliX b₂ v₂]) ∧
      ∀ ρ : Op F (Fin 3),
        gateSeqSup gs (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
          embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCCX a) (gateCCX a)ᴴ ρ)) := by
  refine ⟨⟨_, ⟨e1, 2, 2, a, -a, List.Perm.swap _ _ _⟩, part1 a⟩,
    ⟨_, ⟨eA, eB, eA, 3, 3, a, -a, ?_⟩, part2 a⟩⟩
  refine (List.Perm.swap _ _ _).trans ?_
  refine List.Perm.cons _ ((List.Perm.swap _ _ _).trans ?_)
  exact List.Perm.cons _ (List.Perm.swap _ _ _)
