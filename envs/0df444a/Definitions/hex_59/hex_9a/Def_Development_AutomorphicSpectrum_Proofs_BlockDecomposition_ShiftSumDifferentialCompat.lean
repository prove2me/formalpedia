-- Prove2me | Definitions.hex_59.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:17:21.613329+00:00
-- url     : https://prove2.me/theorems/599a8d9c-e528-5d9f-bfc7-80d6c5ca1a29
-- title:
--   Shift Sum Differential Compat
-- statement:
--   Definitions and structural lemmas for Shift Sum Differential Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftSumDifferentialCompat.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedComplexCohomologyStatement
import Definitions.hex_c9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectSumComplexCohomologyStatement
import Definitions.hex_84.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectSumSystemDescendsStatement
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedSystemDescendsStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_b7.hex_89.Thm_GlobalTheory_T_shifted_complex_cohomology
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.KunGlue.MvSum
variable {K : Type} [Field K]
def shIn (ς : ℤˣ) {k : ℕ} (C : Cx.{1} K) {m n : ℕ} (h : m + k = n) (x : C.X m) : (Sh ς k C).X n :=
  show ∀ m' : {m' : ℕ // m' + k = n}, C.X m'.1 from
    fun m' => (show m = m'.1 by have := m'.2; omega) ▸ x
section Psi
variable {k : ℕ} {C D : Cx.{1} K} (ς : ℤˣ) (g : ∀ {m n : ℕ}, m + k = n → C.X m →ₗ[K] D.X n)
def psi (n : ℕ) : (Sh ς k C).X n →ₗ[K] D.X n where
  toFun w := if h : k ≤ n then g (m := n - k) (by omega) (w ⟨n - k, by omega⟩) else 0
  map_add' x y := by
    split_ifs with h
    · exact map_add _ _ _
    · simp
  map_smul' r x := by
    split_ifs with h
    · exact map_smul _ _ _
    · simp
theorem psi_eq {m n : ℕ} (h : m + k = n) (w : (Sh ς k C).X n) : psi ς g n w = g h (w ⟨m, h⟩) := by
  obtain rfl : m = n - k := by omega
  have hk : k ≤ n := by omega
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hk]
theorem psi_zero {n : ℕ} (h : n < k) (w : (Sh ς k C).X n) : psi ς g n w = 0 := by
  have hk : ¬ k ≤ n := by omega
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hk]
theorem psi_comm
    (hg : ∀ {m n : ℕ} (h : m + k = n) (h' : m + 1 + k = n + 1) (x : C.X m),
      D.d n (g h x) = (ς : ℤ) • g h' (C.d m x))
    (n : ℕ) (w : (Sh ς k C).X n) : D.d n (psi ς g n w) = psi ς g (n + 1) ((Sh ς k C).d n w) := by
  by_cases h : k ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    have h' : m + 1 + k = m + k + 1 := by omega
    rw [psi_eq ς g rfl, psi_eq ς g h', hg rfl h']
    change _ = g h' ((ς : ℤ) • C.d m (w ⟨m, _⟩))
    rw [map_zsmul]
  · rw [psi_zero ς g (by omega), map_zero]
    by_cases h2 : k = n + 1
    · have h0 : 0 + k = n + 1 := by omega
      rw [psi_eq ς g h0]
      change 0 = g h0 0
      rw [map_zero]
    · rw [psi_zero ς g (by omega)]
def shHom
    (hg : ∀ {m n : ℕ} (h : m + k = n) (h' : m + 1 + k = n + 1) (x : C.X m),
      D.d n (g h x) = (ς : ℤ) • g h' (C.d m x)) : Cx.Hom (Sh ς k C) D (RingHom.id K) where
  f n := psi ς g n
  comm n x := psi_comm ς g hg n x
end Psi
theorem psi_nat {k : ℕ} {C C' D D' : Cx.{1} K} (ς : ℤˣ) (g : ∀ {m n : ℕ}, m + k = n → C.X m →ₗ[K] D.X n)
    (g' : ∀ {m n : ℕ}, m + k = n → C'.X m →ₗ[K] D'.X n) (f : Cx.Hom C C' (RingHom.id K))
    (f' : Cx.Hom D D' (RingHom.id K))
    (hn : ∀ {m n : ℕ} (h : m + k = n) (x : C.X m), f'.f n (g h x) = g' h (f.f m x))
    (n : ℕ) (w : (Sh ς k C).X n) : psi ς g' n ((Sh.map ς k f).f n w) = f'.f n (psi ς g n w) := by
  by_cases h : k ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    rw [psi_eq ς g rfl, psi_eq ς g' rfl, hn]
    rfl
  · rw [psi_zero ς g (by omega), psi_zero ς g' (by omega), map_zero]
section Sum
variable {I : Type 1} [DecidableEq I]
def sumHom {E : I → Cx.{1} K} {D : Cx.{1} K} (φ : ∀ i, Cx.Hom (E i) D (RingHom.id K)) :
    Cx.Hom (Dsum E) D (RingHom.id K) where
  f n := DirectSum.toModule K I _ fun i => (φ i).f n
  comm n x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      change D.d n (DirectSum.toModule K I _ (fun i => (φ i).f n) (DirectSum.lof K I (fun i => (E i).X n) i x)) =
        DirectSum.toModule K I _ (fun i => (φ i).f (n + 1))
          (DirectSum.lmap (fun i => (E i).d n) (DirectSum.lof K I (fun i => (E i).X n) i x))
      rw [DirectSum.lmap_lof, DirectSum.toModule_lof, DirectSum.toModule_lof, (φ i).comm]
    | add x y hx hy => simp only [map_add, hx, hy]
theorem sumHom_lof {E : I → Cx.{1} K} {D : Cx.{1} K} (φ : ∀ i, Cx.Hom (E i) D (RingHom.id K)) (n : ℕ) (i : I)
    (x : (E i).X n) : (sumHom φ).f n (DirectSum.lof K I (fun i => (E i).X n) i x) = (φ i).f n x :=
  DirectSum.toModule_lof _ _ _
theorem sumHom_nat {E E' : I → Cx.{1} K} {D D' : Cx.{1} K} (φ : ∀ i, Cx.Hom (E i) D (RingHom.id K))
    (φ' : ∀ i, Cx.Hom (E' i) D' (RingHom.id K)) (a : ∀ i, Cx.Hom (E i) (E' i) (RingHom.id K))
    (b : Cx.Hom D D' (RingHom.id K)) (h : ∀ i n x, (φ' i).f n ((a i).f n x) = b.f n ((φ i).f n x)) (n : ℕ)
    (x : (Dsum E).X n) : (sumHom φ').f n ((Dsum.map a).f n x) = b.f n ((sumHom φ).f n x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    have e : (Dsum.map a).f n (DirectSum.lof K I (fun i => (E i).X n) i x) =
        DirectSum.lof K I (fun i => (E' i).X n) i ((a i).f n x) := DirectSum.lmap_lof _ _ _
    change (sumHom φ').f n ((Dsum.map a).f n (DirectSum.lof K I (fun i => (E i).X n) i x)) =
      b.f n ((sumHom φ).f n (DirectSum.lof K I (fun i => (E i).X n) i x))
    rw [e, sumHom_lof, sumHom_lof, h]
  | add x y hx hy => simp only [map_add, hx, hy]
def eSh (ς : ℤˣ) {k : ℕ} (C : Cx.{1} K) {m n : ℕ} (h : m + k = n) : C.H m ≃ₗ[K] (Sh ς k C).H n :=
  Classical.choose ((GlobalTheory.T.shifted_complex_cohomology ς k C n).2 m h)
variable (k : I → ℕ) (ς : I → ℤˣ) (C : I → Cx.{1} K) (n : ℕ)
abbrev Ix : Type 1 := {v : I × ℕ // v.2 + k v.1 = n}
def reF : (⨁ v : Ix k n, (C v.1.1).H v.1.2) →ₗ[K] ⨁ u, (Sh (ς u) (k u) (C u)).H n :=
  DirectSum.toModule K _ _ fun v =>
    (DirectSum.lof K I (fun u => (Sh (ς u) (k u) (C u)).H n) v.1.1) ∘ₗ (eSh (ς v.1.1) (C v.1.1) v.2).toLinearMap
def reG : (⨁ u, (Sh (ς u) (k u) (C u)).H n) →ₗ[K] ⨁ v : Ix k n, (C v.1.1).H v.1.2 :=
  DirectSum.toModule K I _ fun u =>
    if h : k u ≤ n then
      (DirectSum.lof K (Ix k n) (fun v => (C v.1.1).H v.1.2) ⟨(u, n - k u), by change n - k u + k u = n; omega⟩) ∘ₗ
        (eSh (ς u) (C u) (m := n - k u) (n := n) (by omega)).symm.toLinearMap
    else 0
theorem reG_reF : reG k ς C n ∘ₗ reF k ς C n = LinearMap.id := by
  refine DirectSum.linearMap_ext K fun v => LinearMap.ext fun y => ?_
  obtain ⟨⟨u, m⟩, h⟩ := v
  have h' : m + k u = n := h
  obtain rfl : m = n - k u := by omega
  have hk : k u ≤ n := by omega
  simp only [reF, reG, LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe, dif_pos hk,
    LinearEquiv.symm_apply_apply, LinearMap.id_apply]
theorem reF_reG : reF k ς C n ∘ₗ reG k ς C n = LinearMap.id := by
  refine DirectSum.linearMap_ext K fun u => LinearMap.ext fun y => ?_
  by_cases hk : k u ≤ n
  · simp only [reF, reG, LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe, dif_pos hk,
      LinearEquiv.apply_symm_apply, LinearMap.id_apply]
  · have : Subsingleton ((Sh (ς u) (k u) (C u)).H n) := (GlobalTheory.T.shifted_complex_cohomology (ς u) (k u) (C u) n).1 (by omega)
    rw [Subsingleton.elim y 0, map_zero, map_zero]
def reE : (⨁ v : Ix k n, (C v.1.1).H v.1.2) ≃ₗ[K] ⨁ u, (Sh (ς u) (k u) (C u)).H n :=
  LinearEquiv.ofLinear (reF k ς C n) (reG k ς C n) (reF_reG k ς C n) (reG_reF k ς C n)
variable {D : Cx.{1} K} (g : ∀ (u : I) {m n : ℕ}, m + k u = n → (C u).X m →ₗ[K] D.X n)
  (hg : ∀ (u : I) {m n : ℕ} (h : m + k u = n) (h' : m + 1 + k u = n + 1) (x : (C u).X m),
    D.d n (g u h x) = (ς u : ℤ) • g u h' ((C u).d m x))
end Sum
variable {ι : Type} [DecidableEq ι] {I : Type 1} [DecidableEq I]
def mvHom (k : I → ℕ) (ς : I → ℤˣ) (A : I → Sy.{1} K ι) (T : Sy.{1} K ι)
    (g : ∀ (u : I) (S : Finset ι) {m n : ℕ}, m + k u = n → ((A u).K S).X m →ₗ[K] (T.K S).X n)
    (hd : ∀ (u : I) (S : Finset ι) {m n : ℕ} (h : m + k u = n) (h' : m + 1 + k u = n + 1) (x : ((A u).K S).X m),
      (T.K S).d n (g u S h x) = (ς u : ℤ) • g u S h' (((A u).K S).d m x))
    (hn : ∀ (u : I) {S S' : Finset ι} (hS : S ⊆ S') {m n : ℕ} (h : m + k u = n) (x : ((A u).K S).X m),
      (T.res hS).f n (g u S h x) = g u S' h (((A u).res hS).f m x)) :
    (sumSy fun u => shSy (ς u) (k u) (A u)).Hom T where
  φ S := sumHom (E := fun u => Sh (ς u) (k u) ((A u).K S)) fun u => shHom (ς u) (g u S) (hd u S)
  nat {S S'} h n x :=
    sumHom_nat (E := fun u => Sh (ς u) (k u) ((A u).K S)) (E' := fun u => Sh (ς u) (k u) ((A u).K S'))
      (fun u => shHom (ς u) (g u S) (hd u S)) (fun u => shHom (ς u) (g u S') (hd u S'))
      (fun u => Sh.map (ς u) (k u) ((A u).res h)) (T.res h)
      (fun u n x => psi_nat (ς u) (g u S) (g u S') ((A u).res h) (T.res h) (fun h' x => hn u h h' x) n x) n x
end GlobalTheory.CompanionTheory.KunGlue.MvSum


