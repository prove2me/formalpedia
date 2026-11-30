-- Prove2me | Definitions.hex_b4.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_KsCore
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_KsCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T20:26:00.660688+00:00
-- url     : https://prove2.me/theorems/b40e9534-80b9-48e8-89b2-88b7810c88b4
-- title:
--   Ks Core
-- statement:
--   Definitions and structural lemmas for Ks Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/KsCore.lean

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
namespace KsCore
variable {D : D7} (T : Core D)
abbrev WK (j : ℕ) (κ : WeightFamilies.Wt D j) : Submodule T.Q.c.F (T.R j) := T.C j κ
def MK (j : ℕ) (κ : WeightFamilies.Wt D j) :=
  latOf (T.C j κ) (T.Vs j) (fun la => isVal_valSet la)
def bW (h : LawsCore T) (j : ℕ) (hj : InR D j) (κ : WeightFamilies.Wt D j) :
    Module.Basis (Fin (Module.finrank T.Q.c.F (WK T j κ))) T.Q.c.F (WK T j κ) :=
  haveI := h.fd j hj κ
  haveI : Module.Free T.Q.c.F (WK T j κ) := Module.Free.of_divisionRing _ _
  Module.finBasis T.Q.c.F (WK T j κ)
def coordL {ι : Type} (L : Type) [Field L] [Algebra T.Q.c.F L] {j : ℕ} {κ : WeightFamilies.Wt D j}
    (b : Module.Basis ι T.Q.c.F (WK T j κ)) : WK T j κ →ₗ[T.Q.c.F] (ι → L) :=
  (LinearMap.compLeft (Algebra.linearMap T.Q.c.F L) ι).comp (Finsupp.lcoeFun.comp b.repr.toLinearMap)
variable {G : Type} [Group G]
def KeepsCu (j : ℕ) (κ : WeightFamilies.Wt D j)
    (lev : G → ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) × ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La)) : Prop :=
  ∀ g, ∀ f ∈ T.C j κ, actLev (Xo := T.Q.Xo j) T.Q.c lev g f ∈ T.C j κ
open Classical in

def rhoGeo (j : ℕ) (κ : WeightFamilies.Wt D j)
    (lev : G → ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) × ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La)) :
    G →* Module.End T.Q.c.F (WK T j κ) :=
  if h : ActLev (Xo := T.Q.Xo j) T.Q.c lev ∧ KeepsCu T j κ lev then
    { toFun := fun g => (actLev (Xo := T.Q.Xo j) T.Q.c lev g).restrict (h.2 g)
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        exact actL_one _ _ _ h.1.total h.1.func h.1.one (cusp_le_sec _ _ _ _ _ f.2).1
      map_mul' := by
        intro g g'
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        exact actL_mul _ _ _ h.1.total h.1.func h.1.mul g g' (cusp_le_sec _ _ _ _ _ f.2).1 }
  else 1
set_option synthInstance.maxHeartbeats 400000 in

def actT (j : ℕ) (κ : WeightFamilies.Wt D j)
    (lev : G → ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) × ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La))
    (χ : G →* (T.Q.c.F)ˣ) (g : G) : Module.End T.Q.c.F (WK T j κ) :=
  ((χ g)⁻¹ : (T.Q.c.F)ˣ).val • rhoGeo T j κ lev g
set_option synthInstance.maxHeartbeats 400000 in

def eOf [Fintype G] (j : ℕ) (κ : WeightFamilies.Wt D j)
    (lev : G → ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) × ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La))
    (χ : G →* (T.Q.c.F)ˣ) (eg : G → T.Q.c.F) : Module.End T.Q.c.F (WK T j κ) :=
  ∑ g, eg g • actT T j κ lev χ g
abbrev nrm (j : ℕ) (κ : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) : T.R j → ℝ := T.Ns j κ σ
end KsCore
end Formalism.L2.Pj


