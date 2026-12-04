-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.fst_latB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:28:35.957847+00:00
-- url     : https://prove2.me/submissions/ecc0e877-94eb-4a6b-a8bc-619ce1493a54

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Theorems.hex_3d.hex_12.Thm_Formalism_L2_G_RelativeIndexFlags_latB_col
import Theorems.hex_af.hex_cf.Thm_Formalism_MainNotions_Gaps_Loc_fr_lat_of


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
variable (v : HeightOneSpectrum (𝓞 F))
  (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
include halg
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (B' : GL (Fin n) E) (t : Fin n → v.adicCompletion F) :
    (∃ x ∈ Formalism.L2.Herm.locL v (latB B'), ∀ a, (φ (x a)).1 = t a) ↔
      ∀ a, (((bc (piE v φ) B')⁻¹ : GL (Fin n) (v.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion F)).mulVec t a ∈ v.adicCompletionIntegers F :=
  Formalism.MainNotions.Gaps.Loc.fr_lat_of v φ halg (latB B') B' (fun x hx => hx) 1
    (by rw [Nat.cast_one]; exact v.asIdeal.ne_top_iff_one.1 v.isPrime.ne_top)
    (fun i => by rw [Nat.cast_one, one_smul]; exact latB_col B' i) t
end Formalism.L2.G.RelativeIndexFlags
