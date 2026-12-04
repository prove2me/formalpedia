-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.lat_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:34:13.194298+00:00
-- url     : https://prove2.me/submissions/4adeb9fe-a229-49e4-bc50-e23922283fb4

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Theorems.hex_bb.hex_71.Thm_Formalism_L2_G_RelativeIndexFlags_int_back
import Theorems.hex_20.hex_3d.Thm_Formalism_L2_G_RelativeIndexFlags_bc_eQ_iw
import Theorems.hex_c5.hex_42.Thm_Formalism_L2_G_RelativeIndexFlags_bc_ph_incl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b2.hex_45.Thm_Formalism_L2_G_Cmp_colSpan_eq
import Theorems.hex_5a.hex_82.Thm_Formalism_L2_G_Cmp_gMap_std_eq_iff
import Theorems.hex_36.hex_02.Thm_Formalism_L2_G_Cmp_stabStd_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {p : ℕ} {G : GAtP p} (A : LocAt F E n G)
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (hW : LocInt A) (i : G.comp) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (γ B' : GL (Fin n) E)
    (z : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hpt : A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * z)) (v : Fin G.P.nV)
    (h1 : ∀ a b, (((bc (A.phE v) B')⁻¹ * bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z) * bc (A.phE v) A.B :
      GL (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) _) a b ∈ (A.pl v).1.adicCompletionIntegers F)
    (h2 : ∀ a b, (((bc (A.phE v) A.B)⁻¹ * (bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z))⁻¹ * bc (A.phE v) B' :
      GL (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) _) a b ∈ (A.pl v).1.adicCompletionIntegers F) :
    colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) =
      colSpan (G.P.W v) (((castGL A.rk (G.P.Qq v)).symm (bc (A.iw v) (A.B⁻¹ * γ * B')) : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
        Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := by
  have key : bc ((A.eQ v : G.P.Qq v →+* (A.pl v).1.adicCompletion F)) (castGL A.rk (G.P.Qq v)
      (((castGL A.rk (G.P.Qq v)).symm (bc (A.iw v) (A.B⁻¹ * γ * B')))⁻¹ * g v)) =
      (bc (A.phE v) B')⁻¹ * bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z) * bc (A.phE v) A.B := by
    have h3 := hpt.2 v
    rw [map_mul, map_mul, bc_ph_incl] at h3
    have h4 : bc ((A.eQ v : G.P.Qq v →+* (A.pl v).1.adicCompletion F)) (castGL A.rk (G.P.Qq v) (g v)) =
        (bc (A.phE v) A.B)⁻¹ * (bc (A.phE v) γ * bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z)) * bc (A.phE v) A.B := by
      rw [h3]; group
    rw [map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply, bc_eQ_iw, h4, map_mul, map_mul, map_inv]
    group
  rw [colSpan_eq, colSpan_eq, gMap_std_eq_iff, stabStd_iff]
  constructor
  · refine int_back A hW v _ ?_
    rw [key]
    exact h1
  · refine int_back A hW v _ ?_
    rw [map_inv, map_inv, key]
    have e : ((bc (A.phE v) B')⁻¹ * bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z) * bc (A.phE v) A.B)⁻¹ =
        (bc (A.phE v) A.B)⁻¹ * (bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z))⁻¹ * bc (A.phE v) B' := by group
    rw [e]
    exact h2
end Formalism.L2.G.RelativeIndexFlags
