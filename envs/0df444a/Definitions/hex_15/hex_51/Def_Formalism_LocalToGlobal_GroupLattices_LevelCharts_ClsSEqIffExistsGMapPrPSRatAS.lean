-- Prove2me | Definitions.hex_15.hex_51.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_ClsSEqIffExistsGMapPrPSRatAS
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelCharts_ClsSEqIffExistsGMapPrPSRatAS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:16:10.210504+00:00
-- url     : https://prove2.me/theorems/1551defe-5068-526d-ae0c-ea4d8dfe5d7e
-- title:
--   Cls SEq Iff Exists GMap Pr PSRat AS
-- statement:
--   Definitions and structural lemmas for Cls SEq Iff Exists GMap Pr PSRat AS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/ClsSEqIffExistsGMapPrPSRatAS.lean

import Definitions.hex_13.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_ToFSSymmStab
import Definitions.hex_fc.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsMain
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G Formalism.L2.G.Cmp
open scoped TensorProduct
namespace Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
    {I : LocId L p nV W Qq} {N : ℕ}
abbrev HAS (S : StepG I N) : Subgroup (GAS S) :=
  (ratPts sp.cm.sig S.J (FiniteAdeleRing (𝓞 F) F)).subgroupOf (UPts sp.cm.sig S.J (FiniteAdeleRing (𝓞 F) F))
abbrev KAS (S : StepG I N) : Subgroup (GAS S) :=
  S.U.subgroupOf (UPts sp.cm.sig S.J (FiniteAdeleRing (𝓞 F) F))
abbrev KAS' (S : StepG I N) : Subgroup (GAS S) :=
  (awayG sp.cm.sig S.J S.Uloc p).subgroupOf (UPts sp.cm.sig S.J (FiniteAdeleRing (𝓞 F) F))
abbrev StepG.comp (S : StepG I N) : Type := compG sp.cm.sig S.J S.Uloc p
abbrev StepG.rep (S : StepG I N) (i : S.comp) : GAS S := repG sp.cm.sig S.J S.Uloc p i
def ratAS (S : StepG I N) : UJ (sp.cm.sig : E →+* E) S.J →* GAS S :=
  ((bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))).comp (UJ (sp.cm.sig : E →+* E) S.J).subtype).codRestrict _
    (fun γ => Formalism.UG.P.rational_points_le_holds F E (Fin N) sp.cm.sig S.J (FiniteAdeleRing (𝓞 F) F) ⟨γ, γ.2, rfl⟩)
def clsS (S : StepG I N) (hk : m + 1 = N) (i : S.comp) (Lt : Fin nV → Submodule W (Fin (m + 1) → Qq)) :
    ClassSet (HAS S) (KAS S) :=
  Fib.mkC (HAS S) (KAS S) (S.rep i * jQS S hk (gOf Lt))
end Formalism.L2.G


