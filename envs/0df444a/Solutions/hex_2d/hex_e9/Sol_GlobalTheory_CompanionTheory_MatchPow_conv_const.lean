-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchPow.conv_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:36.714762+00:00
-- url     : https://prove2.me/submissions/ecd1f010-783b-438e-9b8d-05a84dd3be5d

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_06.hex_11.Thm_GlobalTheory_CompanionTheory_MatchPow_isHecke_const_mul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f1.hex_62.Thm_GlobalTheory_CompanionTheory_LocHecke_conv_formula
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
namespace GlobalTheory.CompanionTheory.MatchPow
theorem _root_.solution {K L : Subgroup G} (ho : IsOpen (L : Set G)) (hle : L ≤ K) (hidx : L.relIndex K ≠ 0)
    {f g : G → ℂ} (hf : IsHecke L f) (hg : IsHecke L g) (r : ℂ) (y : G) :
    hint K (fun z => f z * (r * g (z⁻¹ * y))) = r * hint K (fun z => f z * g (z⁻¹ * y)) := by
  have h1 := GlobalTheory.CompanionTheory.LocHecke.conv_formula ho hle hidx hf (isHecke_const_mul r hg) y
  have h2 := GlobalTheory.CompanionTheory.LocHecke.conv_formula ho hle hidx hf hg y
  have e : ∑ᶠ q : G ⧸ L, f q.out * (r * g (q.out⁻¹ * y)) = r * ∑ᶠ q : G ⧸ L, f q.out * g (q.out⁻¹ * y) := by
    rw [mul_finsum]
    exact finsum_congr fun q => by ring
  rw [h1, h2, e, mul_left_comm]
end GlobalTheory.CompanionTheory.MatchPow
