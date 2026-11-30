-- Prove2me | Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:14:57.95807+00:00
-- url     : https://prove2.me/theorems/b5d99ca9-a6cb-4647-a6ec-c547e3f18fcf
-- title:
--   Statement Of Degree And Bound
-- statement:
--   Definitions and structural lemmas for Statement Of Degree And Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
section Sqrt
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
end Sqrt
section Local
open Formalism.BasicNotions.Loc Polynomial UpperTheory.InertGen
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
end Local
def DegreeClauses (D : D7) : Prop :=
  ∀ i : D.nd.Loc, (D.nd.l i = D.host.q ∨ D.nd.l i = D.host.d) →
    ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
      Module.finrank ↥(Formalism.BasicNotions.Loc.K0 (D.nbr i w hw).Kw) ↥(D.nbr i w hw).Kw.1 = 2 ∧
      Module.finrank ℚ_[D.nd.l i] ↥(Formalism.BasicNotions.Loc.Ks (D.nbr i w hw).Kw 1) =
        (D.nd.l i - 1) / 2 * Module.finrank ℚ_[D.nd.l i] ↥(D.nbr i w hw).Kw.1
section Proviso
open Ideal
end Proviso
section Kill
open Formalism.MainNotions.N
variable {D : D7} (ρ : ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
end Kill
end Formalism.MainNotions.EmbeddingTypeJumps
end


