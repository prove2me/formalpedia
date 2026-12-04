-- Prove2me | solution 1 for Formalism.L2.Col.chfok_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:17:16.371131+00:00
-- url     : https://prove2.me/submissions/d073e011-3732-4f42-a561-133a599ad1e4

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_85.hex_27.Def_Formalism_LocalToGlobal_Columns_TargetChF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (hQ : Q = ∅) {p q : DecoF X.E n ST SG Q} (h : p.deco = q.deco) : p = q :=
  Subtype.ext (Prod.ext h (funext fun P => (chfok_false hQ P).elim))
end Formalism.L2.Col
