-- Prove2me | Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
-- name    : WeilConjectures_Etale_RfShriekStalkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:28:35.524184+00:00
-- url     : https://prove2.me/theorems/b9c0b2a6-cc63-5214-92e8-e9473aa948a2
-- title:
--   Stalks of $R^qf_*j_!F$ for a projective compactification over an affine base
-- statement:
--   Let $K$ be perfect, $A$ of finite type over $K$, $j:U\to Y$ an open immersion and $f:Y\to\operatorname{Spec}A$ factoring through a closed immersion into $\mathbb P^N_A$. For a geometric point $s$ and a torsion sheaf $F$, the stalk at $s$ of $R^qf_*(j_!F)$ is isomorphic to the cohomology of the extension by zero of $F$ restricted to the fibre over the residue field of $s$ (`stalkEquiv_affine`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d5.hex_0b.Thm_WeilConjectures_Etale_RfShriek_isTorsionSheaf_shriek
import Definitions.hex_12.hex_59.Def_WeilConjectures_TraceFormula_AdditivityProjStalkHeavy
import Definitions.hex_d6.hex_a2.Def_WeilConjectures_Etale_RfShriekStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^qf_*j_!F$ for a projective compactification over an affine base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open WeilConjectures.TraceFormula.Additivity in

theorem stalkEquiv_affine (K : Type) [Field K] [PerfectField K] (A : Type) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
    (f : Y ⟶ Spec (.of A)) (N : ℕ) (jP : Y ⟶ PN A N) [IsClosedImmersion jP]
    (hjP : jP ≫ PN.toSpec A N = f) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (q : ℕ) (F : SmallEtaleAbelianSheaf U)
    (hF : IsTorsionSheaf F) :
    Nonempty (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj ((shriek j).obj F))) ≃+
      SmallEtaleCohomology (fibreκ f s)
        ((shriek (pullback.snd j (fibreκι f s))).obj
          ((smallEtalePullback (pullback.fst j (fibreκι f s))).obj F)) q) := by
  obtain ⟨e⟩ := projStalkHyp K A Y f N jP hjP Ω s q ((shriek j).obj F) (WeilConjectures.Etale.RfShriek.isTorsionSheaf_shriek j hF)
  exact ⟨e.trans ((P1Proper.ElemFib.extTopEquiv _ q).trans
    (hIso ((shriekBaseChangeIso j (fibreκι f s)).app F) q))⟩

open WeilConjectures.TraceFormula.Additivity

end WeilConjectures.Etale.RfShriek


