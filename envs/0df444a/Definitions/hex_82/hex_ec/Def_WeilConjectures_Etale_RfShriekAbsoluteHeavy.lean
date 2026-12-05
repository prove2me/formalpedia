-- Prove2me | Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
-- name    : WeilConjectures_Etale_RfShriekAbsoluteHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T13:10:39.181575+00:00
-- url     : https://prove2.me/theorems/82ec566b-2910-54d3-a9b5-25155b915f8a
-- title:
--   Cohomological dimension of schemes finite over projective space
-- statement:
--   Let $K$ be algebraically closed and $a:Y\to\mathbb P^N_K$ finite with $\dim Y\le n$. For a prime $\ell\ne\operatorname{char}K$ and a constructible sheaf $G$ on $Y_{ét}$ killed by $\ell$, $H^r(Y,G)=0$ for $r>2n$ (`subsingleton_H_of_finite_PS`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U): $R^qf_*F=0$ for $q>2n$ when $f$ is proper with fibres of dimension $\le n$ and $F$ torsion, p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp
import Theorems.hex_51.hex_ce.Thm_WeilConjectures_TraceFormula_NoetherProj_exists_finite_PS
import Definitions.hex_96.hex_a5.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy4
import Definitions.hex_58.hex_9f.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy1
import Definitions.hex_5e.hex_ac.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy2
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of schemes finite over projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

open WeilConjectures.TraceFormula

attribute [local instance] MvPolynomial.gradedAlgebra

theorem subsingleton_H_of_finite_PS {K : Type} [Field K] [IsAlgClosed K] {N n : ℕ}
    {Y : Scheme.{0}} (a : Y ⟶ Proj.PS K N) [IsFinite a] (hdim : topologicalKrullDim Y ≤ n)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (G : SmallEtaleAbelianSheaf Y) (hG : IsConstructibleTorsion G)
    (hℓG : ℓ • 𝟙 G = 0) (r : ℕ) (hr : 2 * n < r) : Subsingleton (G.H r) := by
  obtain ⟨π, hπ, -⟩ := WeilConjectures.TraceFormula.NoetherProj.exists_finite_PS a hdim
  haveI := hπ
  have hG' := WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite
    WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp π hG
  have hℓG' : ℓ • 𝟙 ((smallEtalePushforward π).obj G) = 0 := TorsionKilling.nsmul_id_map _ hℓG
  have := ModEll.PNHc.pnCdHyp_of' ℓ (Rq.rqConstrHyp ℓ)
    (Rq.rqVanishHyp ℓ) K hℓ n _ hG' hℓG' r hr
  exact (HFiniteEquiv π G r).toEquiv.symm.subsingleton

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek


