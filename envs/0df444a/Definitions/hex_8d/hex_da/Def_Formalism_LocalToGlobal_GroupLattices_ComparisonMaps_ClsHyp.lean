-- Prove2me | Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:30.336567+00:00
-- url     : https://prove2.me/theorems/8dda0449-a2d5-51b6-a2ee-4aa0710ade16
-- title:
--   Cls Hyp
-- statement:
--   Definitions and structural lemmas for Cls Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsHyp.lean

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_ef.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHypA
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
def NotBad (I : LocId L p nV W Qq) : Prop :=
  ∀ v : Fin nV, (gp 0 : 𝓞 F) ∉ (I.plc v).asIdeal ∧ (gp 1 : 𝓞 F) ∉ (I.plc v).asIdeal ∧ (A.T : 𝓞 F) ∉ (I.plc v).asIdeal
abbrev splV (I : LocId L p nV W Qq) (v : Fin nV) :
    E ⊗[F] (I.plc v).adicCompletion F ≃+* (I.plc v).adicCompletion F × (I.plc v).adicCompletion F :=
  I.spl (I.plc v) (I.pl v).2
def IntSplit (I : LocId L p nV W Qq) : Prop :=
  ∀ (v : Fin nV) (t : E ⊗[F] (I.plc v).adicCompletion F), t ∈ intV E (I.plc v) ↔
    (splV I v t).1 ∈ ((I.plc v).adicCompletionIntegers F).toSubring ∧
      (splV I v t).2 ∈ ((I.plc v).adicCompletionIntegers F).toSubring
def SelfDualAtP (I : LocId L p nV W Qq) : Prop :=
  ∀ (v : Fin nV) (y : Fin R.k → E ⊗[F] (I.plc v).adicCompletion F), y ∈ Formalism.L2.Herm.locL (I.plc v) L.Lb ↔
    ∀ z ∈ Formalism.L2.Herm.locL (I.plc v) L.Lb,
      hform (sigR sp.cm.sig ((I.plc v).adicCompletion F))
        (sp.gram0.map (inclE (F := F) ((I.plc v).adicCompletion F))) z y ∈ intV E (I.plc v)
end Formalism.L2.G.Cmp


