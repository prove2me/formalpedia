-- Prove2me | Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:06:15.557072+00:00
-- url     : https://prove2.me/theorems/e9904107-c8db-5f20-af16-e70f279c430f
-- title:
--   Cls Orb
-- statement:
--   Definitions and structural lemmas for Cls Orb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsOrb.lean

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_0c.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PtGComp
import Theorems.hex_f1.hex_44.Thm_Formalism_UG_P_rational_points_le_holds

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
namespace Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
abbrev HA (sp : Spaces R F E) : Subgroup (GA sp) :=
  (ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)).subgroupOf (UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
abbrev KA (L : ColLevel R F E sp gp C A clsLat) : Subgroup (GA sp) :=
  L.U.subgroupOf (UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
abbrev KA' (L : ColLevel R F E sp gp C A clsLat) (p : ℕ) : Subgroup (GA sp) :=
  (Formalism.L2.Herm.awayFrom₂ L p).subgroupOf (UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
def ratA (sp : Spaces R F E) : UJ (sp.cm.sig : E →+* E) sp.gram0 →* GA sp :=
  ((bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))).comp (UJ (sp.cm.sig : E →+* E) sp.gram0).subtype).codRestrict _
    (fun γ => Formalism.UG.P.rational_points_le_holds F E (Fin R.k) sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F) ⟨γ, γ.2, rfl⟩)
end Formalism.L2.G.Cmp


