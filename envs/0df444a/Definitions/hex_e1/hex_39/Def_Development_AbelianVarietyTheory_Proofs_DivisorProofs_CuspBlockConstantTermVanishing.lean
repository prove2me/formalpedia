-- Prove2me | Definitions.hex_e1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:46:05.369921+00:00
-- url     : https://prove2.me/theorems/e13944a9-a588-5a62-868a-1e70de981c81
-- title:
--   Cusp Block Constant Term Vanishing
-- statement:
--   Definitions and structural lemmas for Cusp Block Constant Term Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspBlockConstantTermVanishing.lean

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
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherExtra
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_ba.hex_b4.Thm_GlobalTheory_BlockForms_LeviLoc_compFin_eq_zero
import Theorems.hex_a5.hex_05.Thm_GlobalTheory_BlockForms_LeviLoc_compFin_sigR
import Theorems.hex_22.hex_b1.Thm_GlobalTheory_BlockForms_LeviLoc_fin_symm
import Theorems.hex_53.hex_78.Thm_GlobalTheory_BlockForms_LeviLoc_gl_entry
import Theorems.hex_39.hex_67.Thm_GlobalTheory_BlockForms_LeviLoc_map_formula
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
noncomputable section
namespace GlobalTheory.BlockForms.CuspGrowth
section Esum
variable {m k p : Type} [Fintype m] [Fintype k] [Fintype p]
def esum (M : Matrix m k ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖
end Esum
end GlobalTheory.BlockForms.CuspGrowth
namespace GlobalTheory.BlockForms.CuspGrowth
open GlobalTheory.CuspRep (Ad Cinf sInf infEq continuous_infEq infGL toL)
section Entries
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end Entries
end GlobalTheory.BlockForms.CuspGrowth
namespace GlobalTheory.BlockForms.CuspGrowth
open GlobalTheory.CuspRep (Ad Cinf sInf infEq continuous_infEq infGL toL pFin_infGL)
open GlobalTheory.BlockForms.LeviLoc (gl_entry fin_symm compFin_eq_zero compFin_sigR map_formula)
section Block
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
variable {Φ : AF F ⊗[F] E ≃+* AdeleRing (𝓞 E) E} {j : Ainf F ⊗[F] E ≃+* InfiniteAdeleRing E}
  (hΦ : ∀ z, Φ z = (j (GlobalTheory.LFun.infTens F E z), GlobalTheory.LFun.finAdEquiv F E (GlobalTheory.LFun.finTens F E z)))
include hΦ
end Block
end GlobalTheory.BlockForms.CuspGrowth
namespace GlobalTheory.BlockForms.CuspGrowth
open GlobalTheory.CuspRep (Ad Cinf sInf infEq continuous_infEq infGL toL pFin_infGL)
open GlobalTheory.BlockForms.LeviLoc (gl_entry fin_symm compFin_eq_zero compFin_sigR map_formula)
section Emb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {Xf Yf : Matrix (Fin n) (Fin r) E} {l d : ℕ}
  {h : l + d ≤ r} {ι : GlobalTheory.CuspRep.GA E d →* GAd σ J}
end Emb
end GlobalTheory.BlockForms.CuspGrowth
namespace GlobalTheory.BlockForms.CuspGrowth
open GlobalTheory.CuspRep (Ad Cinf sInf infEq continuous_infEq infGL toL pFin_infGL)
section Inf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {Xf Yf : Matrix (Fin n) (Fin r) E} {l d : ℕ}
  {h : l + d ≤ r} {ι : GlobalTheory.CuspRep.GA E d →* GAd σ J}
end Inf
end GlobalTheory.BlockForms.CuspGrowth
namespace GlobalTheory.BlockForms.CuspGrowth
open GlobalTheory.CuspRep (Ad Cinf sInf infEq continuous_infEq infGL toL pFin_infGL)
section Ht
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {Xf Yf : Matrix (Fin n) (Fin r) E} {l d : ℕ}
  {h : l + d ≤ r} {ι : GlobalTheory.CuspRep.GA E d →* GAd σ J}
end Ht
end GlobalTheory.BlockForms.CuspGrowth


