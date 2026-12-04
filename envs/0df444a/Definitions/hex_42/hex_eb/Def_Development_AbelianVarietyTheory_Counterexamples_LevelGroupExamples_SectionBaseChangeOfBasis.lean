-- Prove2me | Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
-- name    : Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:35:40.982236+00:00
-- url     : https://prove2.me/theorems/42ebad60-d661-590e-940e-432bc8419062
-- title:
--   Section Base Change Of Basis
-- statement:
--   Definitions and structural lemmas for Section Base Change Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/SectionBaseChangeOfBasis.lean

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_3e.hex_3e.Thm_GlobalTheory_CoefChangeCompare_frBor_map
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
namespace GlobalTheory.SecFieldChange
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map
  map_cancel frBor_map hasBC_of)
section Algebra
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
def coord (lam : K' →ₗ[K] K) (R : Type) [CommRing R] [Algebra K R] : K' ⊗[K] R →ₗ[K] R :=
  (TensorProduct.lid K R).toLinearMap ∘ₗ lam.rTensor R
def Ext (K K' R : Type) [Field K] [Field K'] [Algebra K K'] [CommRing R] [Algebra K R] : Type := K' ⊗[K] R
variable {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
instance : CommRing (Ext K K' R) := inferInstanceAs (CommRing (K' ⊗[K] R))
instance algBig : Algebra K' (Ext K K' R) := inferInstanceAs (Algebra K' (K' ⊗[K] R))
instance algSmall : Algebra K (Ext K K' R) := inferInstanceAs (Algebra K (K' ⊗[K] R))
def inR (K' : Type) [Field K'] [Algebra K K'] (R : Type) [CommRing R] [Algebra K R] : R →ₐ[K] Ext K K' R :=
  Algebra.TensorProduct.includeRight
def crd (lam : K' →ₗ[K] K) (v : Ext K K' R) : R := coord lam R v
end Algebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)
end GlobalTheory.SecFieldChange


