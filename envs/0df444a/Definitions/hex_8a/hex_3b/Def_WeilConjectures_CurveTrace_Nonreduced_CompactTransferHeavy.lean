-- Prove2me | Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
-- name    : WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:17.305723+00:00
-- url     : https://prove2.me/theorems/8a3b7da7-93f0-5005-8773-7fb6196e5fa3
-- title:
--   The transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ for a finite $p$
-- statement:
--   For an open immersion $j:U\to Q$ and a finite $p:Q\to P$ with $pj$ flat of finite presentation, `compactTransfer j p F` is $H^2(Q,j_!(pj)^*F)\cong H^2(P,p_*j_!(pj)^*F)\to H^2(P,F)$, the second map induced by the trace with supports (`supportedTrace`).\n\n**Formalization Note.** This bundle holds only this transfer; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ for a finite $p$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat



namespace WeilConjectures.CurveTrace.Nonreduced

/-- The transfer `H²(Q, j_! (j ≫ p)^* F) →+ H²(P, F)`: the finite pushforward isomorphism followed by the trace with supports. -/
def compactTransfer {U Q P : Scheme.{0}} (j : U ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf P) :
    ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)).H 2 →+ F.H 2 :=
  (Sheaf.H.map ((supportedTrace j p).app F) 2).comp
    (HFiniteEquiv p ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) 2).symm.toAddMonoidHom

end WeilConjectures.CurveTrace.Nonreduced


