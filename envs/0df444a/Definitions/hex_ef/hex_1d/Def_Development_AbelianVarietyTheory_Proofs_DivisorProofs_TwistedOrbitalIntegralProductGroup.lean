-- Prove2me | Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:51.17048+00:00
-- url     : https://prove2.me/theorems/ef1ddaf2-d1ac-5023-9afd-f5fbf9bd4f2d
-- title:
--   Twisted Orbital Integral Product Group
-- statement:
--   Definitions and structural lemmas for Twisted Orbital Integral Product Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
namespace GlobalTheory.BCT.OrbProd
section Top
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [T2Space H]
end Top
end GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
section Top2
variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
end Top2
end GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
end GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
section Orb
variable {G : Type} [Group G]
def orbTerm [TopologicalSpace G] (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ) (x : G) : ℂ :=
  (((twCent θ δ ⊓ K.map (MulAut.conj x).toMonoidHom).relIndex (cptPart (twCent θ δ)) : ℕ) : ℂ) *
      avg fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
end Orb
end GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
section Prod
variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
end Prod
end GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
section DC
variable {G G' : Type} [Group G] [Group G']
def dcPair (T K : Subgroup G) (T' K' : Subgroup G') :
    DoubleCoset.Quotient (T : Set G) (K : Set G) × DoubleCoset.Quotient (T' : Set G') (K' : Set G') →
      DoubleCoset.Quotient ((T.prod T' : Subgroup (G × G')) : Set (G × G'))
        ((K.prod K' : Subgroup (G × G')) : Set (G × G')) :=
  fun z => DoubleCoset.mk (T.prod T') (K.prod K') (Quotient.out z.1, Quotient.out z.2)
end DC
end GlobalTheory.BCT.OrbProd
namespace GlobalTheory.BCT.OrbProd
end GlobalTheory.BCT.OrbProd


