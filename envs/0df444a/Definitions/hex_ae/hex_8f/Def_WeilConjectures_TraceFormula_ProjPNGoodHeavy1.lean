-- Prove2me | Definitions.hex_ae.hex_8f.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy1
-- name    : WeilConjectures_TraceFormula_ProjPNGoodHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:42:46.286874+00:00
-- url     : https://prove2.me/theorems/ae8f4469-7260-5c52-9488-7a3ecb10f7b6
-- title:
--   Restriction to the closed fibre of projective space: induction step
-- statement:
--   If `Good` holds for $\mathbb P^N$ over the closed point of $\mathcal O^{sh}_t$, it holds for $\mathbb P^{N+1}$ (`good_PS_succ`). Here `Good g` means that the restriction map $H^q(Y,F)\to H^q(Y_0,g^*F)$ is bijective for every torsion sheaf $F$ and every $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_b5.Def_WeilConjectures_TraceFormula_ProjMuSourceFibre
import Theorems.hex_a4.hex_47.Thm_WeilConjectures_Etale_TorsionKilling_mono_unit_of_lift
import Theorems.hex_e3.hex_94.Thm_WeilConjectures_P1Proper_ElemFib_isTorsionSheaf_pushforward
import Theorems.hex_08.hex_e5.Thm_WeilConjectures_TraceFormula_Proj_Good_P1W
import Theorems.hex_9e.hex_a6.Thm_WeilConjectures_TraceFormula_Proj_exists_lift_mu
import Definitions.hex_00.hex_42.Def_WeilConjectures_TraceFormula_ProjDegShiftHeavy
import Definitions.hex_6e.hex_2b.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy1
import Definitions.hex_a6.hex_78.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy2
import Definitions.hex_f8.hex_39.Def_WeilConjectures_TraceFormula_ProjMuFiniteHeavy2
import Definitions.hex_db.hex_b0.Def_WeilConjectures_TraceFormula_ProjPNSetupHeavy1
import Definitions.hex_3a.hex_68.Def_WeilConjectures_TraceFormula_ProjPNSetupHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction to the closed fibre of projective space: induction step -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

section OSh

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Spec (.of A))

include K in

theorem good_PS_succ (N : ℕ) (hN : Good (ProjSpace.map (OSh t) (κO t) N)) :
    Good (ProjSpace.map (OSh t) (κO t) (N + 1)) := by
  have : IsLocallyNoetherian (PS (OSh t) N) := isLocallyNoetherian_PS K t N

  have h1 : Good (P1W.map (ProjSpace.map (OSh t) (κO t) N)) :=
    Good.P1W _ (hasESurj_PS K t N) hN

  have h2 : Good (gμ (OSh t) N (O' := κO t)) :=
    Good.of_arrowIso _ _ (eSP (OSh t) N).hom (eZμ (OSh t) N).hom (eZμ_comm (OSh t) N) h1

  let m := μ (OSh t) N
  have : Infinite (IsLocalRing.ResidueField (OSh t)) := infinite_of_isSepClosed _
  obtain ⟨lam, hlam⟩ := exists_lam (OSh t) (N + 3)
  have : IsFinite m := isFinite_μ lam hlam
  have : CompactSpace (SP (OSh t) N) := QuasiCompact.compactSpace_of_compactSpace m
  have : QuasiSeparatedSpace (SP (OSh t) N) := quasiSeparatedSpace_of_quasiSeparated m
  refine Good.of_embed _ fun F hF ↦ ?_
  have hF' : HenselPair.IsTorsionSheaf ((smallEtalePullback m).obj F) :=
    P1BaseChange.isTorsionSheaf_pullback m hF
  refine ⟨(smallEtalePushforward m).obj ((smallEtalePullback m).obj F),
    (smallEtalePullbackPushforwardAdjunction m).unit.app F, ?_,
    WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward m hF', ?_⟩
  · exact WeilConjectures.Etale.TorsionKilling.mono_unit_of_lift m (fun _ _ _ s ↦ WeilConjectures.TraceFormula.Proj.exists_lift_mu s) F
  · exact Good.push (IsPullback.of_hasPullback m (ProjSpace.map (OSh t) (κO t) (N + 1))) h2 _ hF'

end OSh

end WeilConjectures.TraceFormula.Proj


