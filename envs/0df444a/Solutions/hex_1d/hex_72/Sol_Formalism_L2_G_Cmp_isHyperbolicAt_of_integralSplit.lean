-- Prove2me | solution 1 for Formalism.L2.G.Cmp.isHyperbolicAt_of_integralSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:36:15.589188+00:00
-- url     : https://prove2.me/submissions/933840e8-3069-4949-bfa3-c90499bc4441

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_ef.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHypA
import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
import Theorems.hex_74.hex_08.Thm_Formalism_L2_G_Cmp_first_iff
import Theorems.hex_f2.hex_82.Thm_Formalism_L2_G_Cmp_stab_of_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.L2.G.Cmp
theorem _root_.solution (I : LocId L p nV W Qq) (hb : NotBad I) (h1 : IntSplit I) (h2 : SelfDualAtP I) : HypAtP I := by
  intro v x hx
  rw [L.Uloc_hyp (I.plc v) (hb v).1 (hb v).2.1 (hb v).2.2]
  have hlev : x ∈ levelVL sp.cm.sig sp.gram0 (I.plc v) L.Lb ↔ x ∈ stabGL (Formalism.L2.Herm.locL (I.plc v) L.Lb) :=
    ⟨fun h => (Subgroup.mem_inf.1 h).2, fun h => Subgroup.mem_inf.2 ⟨hx, h⟩⟩
  have einv : ((frV I v)⁻¹ * bc (fstV I v) x * frV I v)⁻¹ = (frV I v)⁻¹ * bc (fstV I v) x⁻¹ * frV I v := by
    rw [map_inv]; group
  rw [hlev, einv, ← first_iff, ← first_iff]
  constructor
  · intro h
    exact ⟨fun y hy => ⟨_, (h y).1 hy, fun _ => rfl⟩,
      fun y hy => ⟨_, (((stabGL (Formalism.L2.Herm.locL (I.plc v) L.Lb)).inv_mem h) y).1 hy, fun _ => rfl⟩⟩
  · rintro ⟨ha, hb'⟩
    exact stab_of_first (splV I v) (sigR sp.cm.sig ((I.plc v).adicCompletion F)) (I.spl_sig (I.plc v) (I.pl v).2)
      ((I.plc v).adicCompletionIntegers F).toSubring (intV E (I.plc v)) (h1 v) _ _ (h2 v) x hx ha hb'
end Formalism.L2.G.Cmp
