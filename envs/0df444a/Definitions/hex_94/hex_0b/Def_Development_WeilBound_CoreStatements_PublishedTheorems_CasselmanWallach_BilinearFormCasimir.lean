-- Prove2me | Definitions.hex_94.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_BilinearFormCasimir
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_BilinearFormCasimir
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:25:31.75819+00:00
-- url     : https://prove2.me/theorems/940bced1-b859-5942-9b8f-9963d8e258cd
-- title:
--   Bilinear Form Casimir
-- statement:
--   Definitions and structural lemmas for Bilinear Form Casimir, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/BilinearFormCasimir.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
namespace PositivityTheory.CW.ExponentialKSet
variable {n : ℕ}
section Act
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Act
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)}
end PositivityTheory.CW.ExponentialKSet
namespace PositivityTheory.CW
end PositivityTheory.CW
end


