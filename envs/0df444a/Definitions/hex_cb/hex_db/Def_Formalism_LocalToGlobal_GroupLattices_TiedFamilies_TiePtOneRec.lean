-- Prove2me | Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:08:27.715988+00:00
-- url     : https://prove2.me/theorems/cbdb6b41-147a-5f90-aa40-d5a6e36baf64
-- title:
--   Tie Pt One Rec
-- statement:
--   Definitions and structural lemmas for Tie Pt One Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePtOneRec.lean

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
section Gen
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} {p : ℕ} {G : GAtP p}
def HypT {L : ColLevel R F E sp gp C A clsLat} (t : Formalism.L2.Herm.GLevTie L G) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 F)) (h : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) (x : GL (Fin R.k) (E ⊗[F] w.adicCompletion F)),
    x ∈ UPts sp.cm.sig sp.gram0 (w.adicCompletion F) →
    (∀ a b, (((t.fr w h)⁻¹ * bc ((RingHom.fst _ _).comp (t.spl w h).toRingHom) x * t.fr w h : GL (Fin R.k) _) :
      Matrix (Fin R.k) (Fin R.k) _) a b ∈ w.adicCompletionIntegers F) →
    (∀ a b, ((((t.fr w h)⁻¹ * bc ((RingHom.fst _ _).comp (t.spl w h).toRingHom) x * t.fr w h)⁻¹ : GL (Fin R.k) _) :
      Matrix (Fin R.k) (Fin R.k) _) a b ∈ w.adicCompletionIntegers F) → x ∈ L.Uloc w
end Gen
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
end Formalism.L2.G


