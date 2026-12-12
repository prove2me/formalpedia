-- Prove2me | Definitions.hex_04.hex_78.Def_HeilGiraudinCompositeMoment
-- name    : HeilGiraudinCompositeMoment
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:15:40.319759+00:00
-- url     : https://prove2.me/theorems/0478a538-8437-5a2b-a197-9b41242083c9
-- title:
--   Heilbronn Giraudin module GiraudinCompositeMoment
-- statement:
--   Module `GiraudinCompositeMoment` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinCompositeMoment.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_98.hex_91.Def_HeilGiraudinCompositeLattice

/-! Port of `OAI.Geometry.HeilbronnTriangle.PairingDivisor`. -/

namespace OAI


namespace Problem355.PairingDivisor

variable {ι : Type*} [Fintype ι]

def dotHom (x : ι → ℤ) : (ι → ℤ) →+ ℤ :=
  (dotProductBilin ℤ ℤ x).toAddMonoidHom

@[simp] theorem dotHom_apply (x v : ι → ℤ) : dotHom x v = dotProduct x v := rfl

theorem exists_pairing_divisor
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    ∃ g : ℕ, 0 < g ∧ g ∣ E ∧
      L.map (dotHom x) = AddSubgroup.zmultiples (g : ℤ) ∧
      (∀ v ∈ L, (g : ℤ) ∣ dotProduct x v) ∧
      ∃ u ∈ L, dotProduct x u = (g : ℤ) := by
  have hEimage : (E : ℤ) ∈ L.map (dotHom x) := by
    apply AddSubgroup.mem_map.mpr
    refine ⟨E • z, hcontain z, ?_⟩
    change dotProduct x (E • z) = (E : ℤ)
    rw [dotProduct_smul, hprimitive]
    simp
  obtain ⟨a, ha⟩ :=
    (L.map (dotHom x)).isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have ha0 : a ≠ 0 := by
    intro hz
    have hbad := hEimage
    rw [← ha, hz] at hbad
    have heq : (E : ℤ) = 0 := by simpa using hbad
    exact (Nat.ne_of_gt hE) (by exact_mod_cast heq)
  have hmap : L.map (dotHom x) = AddSubgroup.zmultiples (a.natAbs : ℤ) :=
    ((Int.zmultiples_natAbs a).trans ha).symm
  have hdivE : (a.natAbs : ℤ) ∣ (E : ℤ) := by
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact hEimage
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, by exact_mod_cast hdivE, hmap, ?_, ?_⟩
  · intro v hv
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩
  · have hgmem : (a.natAbs : ℤ) ∈ L.map (dotHom x) := by
      rw [hmap]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨u, hu, heq⟩ := AddSubgroup.mem_map.mp hgmem
    exact ⟨u, hu, heq⟩

theorem integer_subgroup_eq_zmultiples_index (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have hindex : H.index = a.natAbs := by rw [← ha, Int.index_zmultiples]
  rw [hindex, Int.zmultiples_natAbs]
  exact ha.symm

noncomputable def pairingDivisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) : ℕ :=
  (L.map (dotHom x)).index

theorem pairing_image (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    L.map (dotHom x) = AddSubgroup.zmultiples (pairingDivisor L x : ℤ) :=
  integer_subgroup_eq_zmultiples_index _

theorem pairingDivisor_dvd_pairing (L : AddSubgroup (ι → ℤ)) (x v : ι → ℤ)
    (hv : v ∈ L) : (pairingDivisor L x : ℤ) ∣ dotProduct x v := by
  apply Int.mem_zmultiples_iff.mp
  rw [← pairing_image]
  exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩

theorem exists_pairing_eq_divisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    ∃ u ∈ L, dotProduct x u = (pairingDivisor L x : ℤ) := by
  have hgmem : (pairingDivisor L x : ℤ) ∈ L.map (dotHom x) := by
    rw [pairing_image]
    exact AddSubgroup.mem_zmultiples _
  exact AddSubgroup.mem_map.mp hgmem

theorem dvd_pairingDivisor_iff (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) (d : ℕ) :
    d ∣ pairingDivisor L x ↔ ∀ v ∈ L, (d : ℤ) ∣ dotProduct x v := by
  constructor
  · intro hd v hv
    have hdInt : (d : ℤ) ∣ (pairingDivisor L x : ℤ) := by exact_mod_cast hd
    exact hdInt.trans (pairingDivisor_dvd_pairing L x v hv)
  · intro hd
    obtain ⟨u, hu, heq⟩ := exists_pairing_eq_divisor L x
    have h := hd u hu
    rw [heq] at h
    exact_mod_cast h

theorem pairingDivisor_pos_and_dvd
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    0 < pairingDivisor L x ∧ pairingDivisor L x ∣ E := by
  obtain ⟨g, hg, hdiv, himage, _, _⟩ :=
    exists_pairing_divisor L x z hprimitive E hE hcontain
  have heq : pairingDivisor L x = g := by
    unfold pairingDivisor
    rw [himage, Int.index_zmultiples, Int.natAbs_natCast]
  exact heq.symm ▸ ⟨hg, hdiv⟩

end Problem355.PairingDivisor

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.RowLatticeDuality`. -/

namespace OAI


noncomputable section

namespace Problem355.RowLattice

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

lemma mapped_rowImage_annihilator_iff (f : R →+* S)
    (C : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → S) :
    (∀ v, v ∈ rowImage C → (fun i => f (v i)) ⬝ᵥ x = 0) ↔
      (C.map f) *ᵥ x = 0 := by
  constructor
  · intro h
    funext i
    have hv : C.row i ∈ rowImage C :=
      ⟨Pi.single i 1, Matrix.single_one_vecMul i C⟩
    exact h (C.row i) hv
  · intro h v hv
    obtain ⟨w, hw⟩ := hv
    change w ᵥ* C = v at hw
    rw [← hw]
    have hm : (fun i => f ((w ᵥ* C) i)) = (f ∘ w) ᵥ* C.map f := by
      funext i
      exact f.map_vecMul C w i
    rw [hm, ← Matrix.dotProduct_mulVec, h]
    simp

lemma reduction_dotProduct (d : ℕ) (v x : Fin 3 → ℤ) :
    reduction d v ⬝ᵥ reduction d x = (v ⬝ᵥ x : ℤ) := by
  simpa [reduction, Function.comp_def] using ((Int.castRingHom (ZMod d)).map_dotProduct v x).symm

lemma dvd_dotProduct_iff (d : ℕ) (v x : Fin 3 → ℤ) :
    (d : ℤ) ∣ v ⬝ᵥ x ↔ reduction d v ⬝ᵥ reduction d x = 0 := by
  rw [reduction_dotProduct, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma map_reduction {h d : ℕ} (hd : d ∣ h) (v : Fin 3 → ℤ) :
    (fun i => ZMod.castHom hd (ZMod d) (reduction h v i)) = reduction d v := by
  funext i
  simp [reduction]

theorem forall_dvd_dotProduct_iff {h d : ℕ} (hd : d ∣ h)
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) (x : Fin 3 → ℤ) :
    (∀ v, v ∈ integerRowLattice h C → (d : ℤ) ∣ v ⬝ᵥ x) ↔
      (C.map (ZMod.castHom hd (ZMod d))) *ᵥ reduction d x = 0 := by
  constructor
  · intro H
    apply (mapped_rowImage_annihilator_iff (ZMod.castHom hd (ZMod d)) C
      (reduction d x)).mp
    intro w hw
    obtain ⟨v, hv⟩ := reduction_surjective h w
    have hmem : v ∈ integerRowLattice h C := by
      change reduction h v ∈ rowImage C
      rw [hv]
      exact hw
    have hzero := (dvd_dotProduct_iff d v x).mp (H v hmem)
    rw [← hv, map_reduction hd]
    exact hzero
  · intro H v hv
    apply (dvd_dotProduct_iff d v x).mpr
    have hm := (mapped_rowImage_annihilator_iff (ZMod.castHom hd (ZMod d)) C
      (reduction d x)).mpr H
    have hz := hm (reduction h v) hv
    simpa only [map_reduction hd] using hz

theorem dvd_dotGenerator_iff {h d : ℕ} (hd : d ∣ h)
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) (x : Fin 3 → ℤ) (g : ℤ)
    (hdiv : ∀ v, v ∈ integerRowLattice h C → g ∣ v ⬝ᵥ x)
    (hgen : ∃ v, v ∈ integerRowLattice h C ∧ v ⬝ᵥ x = g) :
    (d : ℤ) ∣ g ↔
      (C.map (ZMod.castHom hd (ZMod d))) *ᵥ reduction d x = 0 := by
  rw [← forall_dvd_dotProduct_iff hd C x]
  constructor
  · intro hg v hv
    exact hg.trans (hdiv v hv)
  · intro H
    obtain ⟨v, hv, hvg⟩ := hgen
    simpa only [hvg] using H v hv

theorem dotGenerator_dvd_larger_power
    (B k b e : ℕ) (hbe : b ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      DiagonalStabilizer.diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))))
    (x : Fin 3 → ℤ) (g : ℤ)
    (hdiv : ∀ v, v ∈ integerRowLattice (B ^ k) C → g ∣ v ⬝ᵥ x)
    (hprimitive : ∃ z : Fin 3 → ℤ, z ⬝ᵥ x = 1) :
    g ∣ (B ^ e : ℕ) := by
  obtain ⟨z, hz⟩ := hprimitive
  have hm := nsmul_mem_integerRowLattice_prime_power B k b e hbe C P Q hC z
  have hg := hdiv ((B ^ e) • z) hm
  have hs : ((B ^ e) • z) ⬝ᵥ x = (B ^ e : ℕ) * (z ⬝ᵥ x) := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  simpa only [hs, hz, mul_one] using hg

end Problem355.RowLattice

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.LatticeShell`. -/

namespace OAI


namespace Problem355.LatticeShell

open Finset

theorem sum_powers_le_twice_last (B : ℝ) (hB : 2 ≤ B)
    (f : ℕ → ℕ) (hf : ∀ j, f j + 1 ≤ f (j + 1)) (e : ℕ) :
    ∑ j ∈ range (e + 1), B ^ f j ≤ 2 * B ^ f e := by
  have hB0 : 0 ≤ B := by linarith
  induction e with
  | zero =>
    simp only [zero_add, sum_range_one]
    linarith [pow_nonneg hB0 (f 0)]
  | succ e ih =>
    rw [sum_range_succ]
    have hstep : 2 * B ^ f e ≤ B ^ f (e + 1) := by
      calc
        2 * B ^ f e ≤ B * B ^ f e :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hB0 _)
        _ = B ^ (f e + 1) := by rw [pow_succ]; ring
        _ ≤ B ^ f (e + 1) := pow_le_pow_right₀ (by linarith) (hf e)
    linarith

theorem sum_divisor_exponents_le (B : ℝ) (hB : 2 ≤ B)
    (b e : ℕ) (hbe : b ≤ e) :
    ∑ j ∈ range (e + 1), B ^ (2 * j - (j - b)) ≤ 2 * B ^ (b + e) := by
  have hstep : ∀ j : ℕ,
      (2 * j - (j - b)) + 1 ≤ 2 * (j + 1) - (j + 1 - b) := by
    intro j
    omega
  have hlast : 2 * e - (e - b) = b + e := by omega
  simpa only [hlast] using
    sum_powers_le_twice_last B hB (fun j => 2 * j - (j - b)) hstep e

theorem card_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ s, ∀ i, x i % q = r i) :
    s.card ≤ (hi / q + 1 - lo / q).toNat ^ d := by
  classical
  let F : ↥s → (Fin d → ↥(Icc (lo / q) (hi / q))) := fun x i =>
    ⟨x.val i / q, mem_Icc.mpr
      ⟨Int.ediv_le_ediv hq (hbox x.val x.property i).1,
       Int.ediv_le_ediv hq (hbox x.val x.property i).2⟩⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hdiv : x.val i / q = y.val i / q :=
      congrArg Subtype.val (congrFun hxy i)
    calc
      x.val i = x.val i % q + q * (x.val i / q) :=
        (Int.emod_add_mul_ediv _ _).symm
      _ = y.val i % q + q * (y.val i / q) := by
        rw [hdiv, hres x.val x.property i, hres y.val y.property i]
      _ = y.val i := Int.emod_add_mul_ediv _ _
  have hc := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Int.card_Icc] using hc

theorem symmetric_quotient_length_le (R q : ℕ) (hq : 0 < q) :
    ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ≤ 2 * (R / q) + 2 := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  apply Int.toNat_le.mpr
  rw [Int.neg_ediv]
  have hs : (q : ℤ).sign = 1 := Int.sign_eq_one_of_pos hqz
  rw [hs]
  push_cast
  rw [← Int.natCast_ediv]
  split_ifs <;> omega

theorem card_symmetric_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (R q : ℕ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, x i % (q : ℤ) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  calc
    s.card ≤ ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ^ d :=
      card_box_residue_le s (-(R : ℤ)) R q (by exact_mod_cast hq) r hbox hres
    _ ≤ (2 * (R / q) + 2) ^ d :=
      Nat.pow_le_pow_left (symmetric_quotient_length_le R q hq) d

theorem card_symmetric_box_zmod_residue_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (r : Fin d → ZMod q)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, (x i : ZMod q) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  let : NeZero q := ⟨by omega⟩
  apply card_symmetric_box_residue_le s R q hq (fun i => ((r i).val : ℤ)) hbox
  intro x hx i
  rw [← ZMod.val_intCast, hres x hx i]

theorem card_symmetric_box_residues_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    s.card ≤ (2 * (R / q) + 2) ^ d * T.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hres
  intro r hr
  apply card_symmetric_box_zmod_residue_le _ R q hq r
  · intro x hx i
    exact hbox x (mem_filter.mp hx).1 i
  · intro x hx i
    exact congrFun (mem_filter.mp hx).2 i

theorem card_symmetric_box_residues_le_real {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 1 ≤ (R : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hq0).mpr
    simpa using (show (q : ℝ) ≤ R by exact_mod_cast hqR)
  have hdiv : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hfactor : ((2 * (R / q) + 2 : ℕ) : ℝ) ≤ 4 * (R : ℝ) / (q : ℝ) := by
    push_cast
    rw [mul_div_assoc]
    linarith
  have hcount : (s.card : ℝ) ≤
      ((2 * (R / q) + 2 : ℕ) : ℝ) ^ d * (T.card : ℝ) := by
    exact_mod_cast card_symmetric_box_residues_le s R q hq T hbox hres
  exact hcount.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hfactor d) (by positivity))

theorem card_symmetric_box_of_residue_density_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q)) (D : ℝ) (hD : 0 < D)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T)
    (hT : (T.card : ℝ) ≤ (q : ℝ) ^ d / D) :
    (s.card : ℝ) ≤ 4 ^ d * (R : ℝ) ^ d / D := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) :=
      card_symmetric_box_residues_le_real s R q hq hqR T hbox hres
    _ ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * ((q : ℝ) ^ d / D) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 4 ^ d * (R : ℝ) ^ d / D := by
      rw [div_pow, mul_pow]
      field_simp

end Problem355.LatticeShell

end OAI

namespace Heilbronn.Giraudin
noncomputable section

open Matrix Finset OAI.Problem355 DiagonalKernel PairingDivisor OrbitSampling

private abbrev redMat (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) :=
  A.map (Int.castRingHom (ZMod m))

private lemma cast_redMat {m n : ℕ} (hd : n ∣ m) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (redMat m A).map (ZMod.castHom hd (ZMod n)) = redMat n A := by
  ext i j
  simp [redMat]

lemma dvd_pairingDivisor_rowLatticeAt {h m : ℕ} (hm : m ∣ h)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) :
    m ∣ pairingDivisor (rowLatticeAt h A) x ↔ redMat m A *ᵥ RowLattice.reduction m x = 0 := by
  rw [dvd_pairingDivisor_iff]
  simp_rw [dotProduct_comm x]
  rw [RowLattice.forall_dvd_dotProduct_iff hm, cast_redMat]

private def crtKernelEquiv {m n : ℕ} (hc : m.Coprime n) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    Kernel (redMat (m * n) A) ≃ Kernel (redMat m A) × Kernel (redMat n A) := by
  let L := crtLeft hc
  let R := crtRight hc
  have hL (z : Fin 3 → ZMod (m * n)) (i : Fin 3) :
      L ((redMat (m * n) A *ᵥ z) i) = (redMat m A *ᵥ (L ∘ z)) i := by
    simp [L, redMat, mulVec, dotProduct]
  have hR (z : Fin 3 → ZMod (m * n)) (i : Fin 3) :
      R ((redMat (m * n) A *ᵥ z) i) = (redMat n A *ᵥ (R ∘ z)) i := by
    simp [R, redMat, mulVec, dotProduct]
  let join (u : Fin 3 → ZMod m) (v : Fin 3 → ZMod n) :=
    fun i => (ZMod.chineseRemainder hc).symm (u i, v i)
  have hjL (u v) (i : Fin 3) : L (join u v i) = u i :=
    congrArg Prod.fst ((ZMod.chineseRemainder hc).apply_symm_apply (u i, v i))
  have hjR (u v) (i : Fin 3) : R (join u v i) = v i :=
    congrArg Prod.snd ((ZMod.chineseRemainder hc).apply_symm_apply (u i, v i))
  refine ⟨fun z => (⟨L ∘ z.1, ?_⟩, ⟨R ∘ z.1, ?_⟩),
    fun z => ⟨join z.1.1 z.2.1, ?_⟩, ?_, ?_⟩
  · funext i
    rw [← hL, z.2, Pi.zero_apply, map_zero]; rfl
  · funext i
    rw [← hR, z.2, Pi.zero_apply, map_zero]; rfl
  · funext i
    apply crt_joint_injective hc
    · change L _ = L _
      rw [hL, show L ∘ join z.1.1 z.2.1 = z.1.1 from funext (hjL _ _), z.1.2]
      simp
    · change R _ = R _
      rw [hR, show R ∘ join z.1.1 z.2.1 = z.2.1 from funext (hjR _ _), z.2.2]
      simp
  · intro z
    apply Subtype.ext
    funext i
    apply crt_joint_injective hc
    · exact hjL _ _ _
    · exact hjR _ _ _
  · intro z
    exact Prod.ext (Subtype.ext (funext (hjL _ _))) (Subtype.ext (funext (hjR _ _)))

private lemma card_kernel_redMat_prime {p k i : ℕ} (hp : p.Prime)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (d : PrimePowerData p k (redMat (p ^ k) A)) (hi : i ≤ d.e) :
    Nat.card (Kernel (redMat (p ^ i) A)) * p ^ (i + (i - d.b)) = (p ^ i) ^ 3 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h := card_kernel_reduction_density p k i d.b d.e (hi.trans d.e_le_k) hi
    (redMat (p ^ k) A) d.left d.right (by simpa only [Nat.cast_pow] using d.diagonalization)
  rwa [cast_redMat] at h

private lemma pow_cube_mul_div_density (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (i j b c : ℕ) :
    (p ^ i * q ^ j) ^ 3 / (p ^ (i + (i-b)) * q ^ (j + (j-c))) =
      p ^ (2 * i - (i-b)) * q ^ (2 * j - (j-c)) := by
  rw [div_eq_iff (by positivity), mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm,
    ← pow_add, ← pow_add]
  congr 2 <;> omega

private lemma dvd_prime_pair_pow {p q e f g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hg : g ∣ p^e * q^f) : ∃ i ≤ e, ∃ j ≤ f, g = p^i * q^j := by
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime
    (Nat.coprime_pow_primes e f hp hq hne)).mpr hg
  obtain ⟨i, hi, h₁⟩ := (Nat.dvd_prime_pow hp).mp (g.gcd_dvd_right (p^e))
  obtain ⟨j, hj, h₂⟩ := (Nat.dvd_prime_pow hq).mp (g.gcd_dvd_right (q^f))
  exact ⟨i, hi, j, hj, by rw [← h₁, ← h₂, h]⟩

/-- The joint CRT density, and not a product of the two averaged moments, bounds the cubic
pairing moment of the composite lattice over primitive points in a box. -/
theorem composite_pairing_moment {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData p k (redMat (p ^ k) A)) (b : PrimePowerData q l (redMat (q ^ l) A))
    (S : Finset (Fin 3 → ℤ)) (R : ℕ) (hR : p ^ a.e * q ^ b.e ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hprim : ∀ x ∈ S, ∃ z : Fin 3 → ℤ, x ⬝ᵥ z = 1) :
    ∑ x ∈ S, (pairingDivisor (rowLatticeAt (p ^ k * q ^ l) A) x : ℝ)^3 ≤
      256 * (R : ℝ)^3 * ((p : ℝ)^a.b * (q : ℝ)^b.b * ((p : ℝ)^a.e * (q : ℝ)^b.e)) := by
  classical
  let L := rowLatticeAt (p ^ k * q ^ l) A
  let g := pairingDivisor L
  have hdiv x (hx : x ∈ S) : g x ∣ p ^ a.e * q ^ b.e := by
    obtain ⟨z, hz⟩ := hprim x hx
    refine (pairingDivisor_pos_and_dvd L x z hz (p ^ a.e * q ^ b.e)
      (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (fun v => ?_)).2
    dsimp [L]
    rw [rowLatticeAt_crt (Nat.coprime_pow_primes k l hp hq hne)]
    constructor
    · rw [mul_comm, mul_smul]
      exact AddSubgroup.nsmul_mem _ (a.multiple_mem_row_lattice v) _
    · rw [mul_smul]
      exact AddSubgroup.nsmul_mem _ (b.multiple_mem_row_lattice v) _
  let P := range (a.e + 1) ×ˢ range (b.e + 1)
  let m (u : ℕ × ℕ) := p ^ u.1 * q ^ u.2
  have hterm (u : ℕ × ℕ) (hu : u ∈ P) :
      ((S.filter (fun x => m u ∣ g x)).card : ℝ) * (m u : ℝ)^3 ≤
      64 * (R : ℝ)^3 * ((p : ℝ) ^ (2*u.1-(u.1-a.b)) *
        (q : ℝ) ^ (2*u.2-(u.2-b.b))) := by
    have hi : u.1 ≤ a.e := by simpa [P, Nat.lt_succ_iff] using (mem_product.mp hu).1
    have hj : u.2 ≤ b.e := by simpa [P, Nat.lt_succ_iff] using (mem_product.mp hu).2
    have hm : 0 < m u := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    have hmd : m u ∣ p ^ k * q ^ l := Nat.mul_dvd_mul
      (pow_dvd_pow p (hi.trans a.e_le_k)) (pow_dvd_pow q (hj.trans b.e_le_k))
    have hmR : m u ≤ R := (Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hi)
      (Nat.pow_le_pow_right hq.pos hj)).trans hR
    have : NeZero (m u) := ⟨hm.ne'⟩
    let T := univ.filter (fun z : Fin 3 → ZMod (m u) => redMat (m u) A *ᵥ z = 0)
    let D := (p : ℝ) ^ (u.1 + (u.1-a.b)) * (q : ℝ) ^ (u.2 + (u.2-b.b))
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hD : 0 < D := by dsimp [D]; positivity
    have hTcard : Nat.card (Kernel (redMat (m u) A)) = T.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc := Nat.card_congr (crtKernelEquiv (Nat.coprime_pow_primes u.1 u.2 hp hq hne) A)
    rw [Nat.card_prod] at hc
    change Nat.card (Kernel (redMat (m u) A)) = _ at hc
    have hden : T.card * (p ^ (u.1 + (u.1-a.b)) * q ^ (u.2 + (u.2-b.b))) = (m u)^3 := by
      rw [← hTcard, hc, mul_mul_mul_comm, card_kernel_redMat_prime hp A a hi,
        card_kernel_redMat_prime hq A b hj]
      exact (mul_pow _ _ _).symm
    have hT : (T.card : ℝ) ≤ (m u : ℝ)^3 / D := by
      apply (le_div_iff₀ hD).mpr
      dsimp [D]
      exact_mod_cast hden.le
    have hcount := LatticeShell.card_symmetric_box_of_residue_density_le
      (S.filter (fun x => m u ∣ g x)) R (m u) hm hmR T D hD
      (fun x hx => hbox x (mem_filter.mp hx).1) (fun x hx => by
        exact mem_filter.mpr ⟨mem_univ _, (dvd_pairingDivisor_rowLatticeAt hmd A x).mp
          (mem_filter.mp hx).2⟩) hT
    calc
      _ ≤ 4^3 * (R : ℝ)^3 / D * (m u : ℝ)^3 :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        simp only [m, Nat.cast_mul, Nat.cast_pow, D, pow_cube_mul_div_density _ _ hp' hq']
        norm_num
  calc
    _ ≤ ∑ x ∈ S, ∑ u ∈ P, if m u ∣ g x then (m u : ℝ)^3 else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i, hi, j, hj, hg⟩ := dvd_prime_pair_pow hp hq hne (hdiv x hx)
      have hu : (i,j) ∈ P := mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
      have hxe : g x = m (i,j) := hg
      rw [show (pairingDivisor _ x : ℝ)^3 =
        (if m (i,j) ∣ g x then (m (i,j) : ℝ)^3 else 0) by change (g x : ℝ)^3 = _; simp [hxe]]
      exact single_le_sum (f := fun u => if m u ∣ g x then (m u : ℝ)^3 else 0)
        (fun u _ => by split <;> positivity) hu
    _ = ∑ u ∈ P, ((S.filter (fun x => m u ∣ g x)).card : ℝ) * (m u : ℝ)^3 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ P, 64 * (R : ℝ)^3 * ((p : ℝ) ^ (2*u.1-(u.1-a.b)) *
        (q : ℝ) ^ (2*u.2-(u.2-b.b))) := sum_le_sum hterm
    _ ≤ _ := by
      have h₁ := LatticeShell.sum_divisor_exponents_le (p : ℝ) (by exact_mod_cast hp.two_le)
        a.b a.e a.b_le_e
      have h₂ := LatticeShell.sum_divisor_exponents_le (q : ℝ) (by exact_mod_cast hq.two_le)
        b.b b.e b.b_le_e
      simp only [P, ← mul_sum, sum_product, ← sum_mul]
      calc
        _ ≤ 64 * (R : ℝ)^3 * ((2 * (p : ℝ)^(a.b+a.e)) * (2 * (q : ℝ)^(b.b+b.e))) := by
          gcongr
        _ = _ := by rw [pow_add, pow_add]; ring

end
end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.composite_pairing_moment


