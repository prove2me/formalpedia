-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.Gc_diagonal_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:37.058484+00:00
-- url     : https://prove2.me/submissions/0c506ee5-b614-4ca6-b4af-8c4231dd1c1f

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_95.hex_12.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_scalC_mulVec
import Theorems.hex_5b.hex_21.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_ratV_smul
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal



set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
theorem _root_.solution (F : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k) (z : ℂ)
    (l : Projectivization k (ι → k)) (d : kˣ) (x : IdeleGroup k) :
    Gc F ω z l (diagonal k d * x) =
      F (((scalC x : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ ratV ((d : k) • l.rep)) *
        ((ω.toIdele x : ℂ) * ((ideleModule k x : ℝ) : ℂ) ^ z) := by
  have e : ((diagonal k d * x : IdeleGroup k) : 𝔸[k]) • ratV l.rep =
      ((scalC x : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ ratV ((d : k) • l.rep) := by
    rw [scalC_mulVec, ratV_smul, Units.val_mul, coe_diagonal, smul_smul, mul_comm]
  rw [Gc, e, map_mul, HeckeCharacter.toIdele_diagonal, map_mul, ideleModule_diagonal, one_mul,
    one_mul, mul_assoc]
end GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
