-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.tt_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:49.842508+00:00
-- url     : https://prove2.me/submissions/94e49aaf-2317-4f2b-9254-ad8648026980

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_9a.hex_c3.Thm_Formalism_L2_DIV_BlockDat_lf_fE_inj
import Theorems.hex_e7.hex_16.Thm_Formalism_L2_DIV_BlockDat_lf_Tl_isLattice
import Theorems.hex_1e.hex_d5.Thm_Formalism_L2_DIV_BlockDat_lf_cutZ_isLattice
import Theorems.hex_09.hex_15.Thm_Formalism_L2_DIV_BlockDat_lf_cutZ_le
import Theorems.hex_f1.hex_18.Thm_Formalism_L2_DIV_BlockDat_tt_fE_lPr
import Theorems.hex_a4.hex_f3.Thm_Formalism_L2_DIV_BlockDat_tt_fix
import Theorems.hex_53.hex_f5.Thm_Formalism_DivisionValues_exponent_index_lattice_idxB
import Theorems.hex_08.hex_59.Thm_Formalism_DivisionValues_exponent_index_lattice_idx_smLat
import Theorems.hex_26.hex_20.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_matLat
import Theorems.hex_c3.hex_ec.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_smLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hZ : B.Z0 ℓ Z = ⊤) (N : ℕ) (hN : 0 < N)
    (ha : ∀ y ∈ B.S.lvlNab B.r ℓ.P ℓ.ψ,
      (N : K) • (B.vProj ℓ).mulVec ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y) ∈ B.S.nabLat)
    (hb : ∀ u : Fin B.S.dim → K, (B.vProj ℓ).mulVec u = u → (N : K) • u ∈ B.S.nabLat →
      ∃ y ∈ B.S.lvlNab B.r ℓ.P ℓ.ψ, (B.vProj ℓ).mulVec ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y) = u)
    (w : HeightOneSpectrum (𝓞 K)) : (B.etaW ℓ Z w : ℤ) = (B.dZ ℓ Z : ℤ) * vw w (N : K) := by
  have hNK : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hfl : ∀ y, (B.fE ℓ Z).mulVec ((B.lPr ℓ Z).mulVec y) =
      (B.vProj ℓ).mulVec ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y) := by
    intro y
    rw [Matrix.mulVec_mulVec, tt_fE_lPr h hZ, Matrix.mulVec_mulVec]
  have hcut : B.cutZ ℓ Z = exponent_index_lattice.smLat (N : K) (B.Tl ℓ Z) := by
    ext x
    rw [exponent_index_lattice.mem_smLat]
    constructor
    · intro hx
      have hx' : (B.fE ℓ Z).mulVec x ∈ B.S.nabLat := hx
      obtain ⟨y, hy, hyu⟩ := hb ((N : K)⁻¹ • (B.fE ℓ Z).mulVec x)
        (by rw [Matrix.mulVec_smul, tt_fix h]) (by rw [smul_smul, mul_inv_cancel₀ hNK, one_smul]; exact hx')
      refine ⟨(B.lPr ℓ Z).mulVec y, (exponent_index_lattice.mem_matLat _ _ _).2 ⟨y, hy, rfl⟩, ?_⟩
      apply lf_fE_inj (B := B) (ℓ := ℓ)
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, hfl, hyu, smul_smul,
        mul_inv_cancel₀ hNK, one_smul]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (exponent_index_lattice.mem_matLat _ _ _).1 hz
      show (B.fE ℓ Z).mulVec ((N : K) • (B.lPr ℓ Z).mulVec y) ∈ B.S.nabLat
      rw [Matrix.mulVec_smul, hfl]
      exact ha y hy
  have hT := lf_Tl_isLattice (Z := Z) h
  have hC := lf_cutZ_isLattice (Z := Z) h
  have h1 := exponent_index_lattice.idx_smLat w (B.Tl ℓ Z) hT hNK
  rw [← hcut] at h1
  have h2 := (exponent_index_lattice.idxB w (B.Tl ℓ Z) (B.cutZ ℓ Z) (B.Tl ℓ Z) hT hC hT).2.2 (lf_cutZ_le (Z := Z) h)
  unfold etaW
  rw [← h2, h1]
end Formalism.L2.DIV.BlockDat
