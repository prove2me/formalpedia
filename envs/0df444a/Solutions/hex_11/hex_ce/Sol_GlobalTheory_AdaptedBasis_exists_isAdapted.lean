-- Prove2me | solution 1 for GlobalTheory.AdaptedBasis.exists_isAdapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:08:43.312955+00:00
-- url     : https://prove2.me/submissions/94e75adb-1785-453d-b1c3-7040c5d401c0

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_dd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisWittFrame
import Theorems.hex_41.hex_d9.Thm_GlobalTheory_AdaptedBasis_exists_adapted
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.AdaptedBasis
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → ∃ C : GL (Fin n) E, GlobalTheory.BlockForms.IsAdapted σ J Xf Yf C := by
  intro F E _ _ _ _ _ _ σ hσ n J hJ r X Y hW
  obtain ⟨hle, C, hX, hY, hperp⟩ := GlobalTheory.AdaptedBasis.exists_adapted (X := X) (Y := Y)
    (A := Formalism.UG.cT (σ : E →+* E) X * J) (B := Formalism.UG.cT (σ : E →+* E) Y * J) hW.xx hW.xy (GlobalTheory.StdPar.yx hσ hJ hW) hW.yy
  exact ⟨C, ⟨hle, hX, hY, (fun i h1 h2 => (hperp i h1 h2).1), (fun i h1 h2 => (hperp i h1 h2).2)⟩⟩
end GlobalTheory.AdaptedBasis
