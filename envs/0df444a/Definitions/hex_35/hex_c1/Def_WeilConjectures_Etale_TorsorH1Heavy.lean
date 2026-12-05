-- Prove2me | Definitions.hex_35.hex_c1.Def_WeilConjectures_Etale_TorsorH1Heavy
-- name    : WeilConjectures_Etale_TorsorH1Heavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:13.790144+00:00
-- url     : https://prove2.me/theorems/35c16027-da24-5f2a-be1d-d6fb1f36b25b
-- title:
--   $H^1$ with coefficients in locally constant functions dies on a finite étale cover
-- statement:
--   For $Z\cong\operatorname{Spec}R$ and a finite abelian group $\iota$, every class of $H^1(Z_{ét},\mathcal{LC}_\iota)$ vanishes after pullback to $\operatorname{Spec}C$ for some finite, faithfully flat, étale $R$-algebra $C$ (`exists_finiteEtale_restrict_eq_zero_LC`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover
import Theorems.hex_98.hex_8f.Thm_WeilConjectures_Etale_Torsor_exists_faithfullyFlat_lifts
import Theorems.hex_8a.hex_b1.Thm_WeilConjectures_Etale_Torsor_exists_lifts_descAlg
import Definitions.hex_20.hex_ba.Def_WeilConjectures_Etale_TorsorBasicHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1$ with coefficients in locally constant functions dies on a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)

theorem exists_finiteEtale_restrict_eq_zero_LC {ι : Type u} [AddCommGroup ι] [Finite ι]
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology Z) (topEtale Z))
      (LocConstU.LC (X := Z) (coef ι)) 1) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
      Module.Finite R C ∧ Module.FaithfullyFlat R C ∧
      (Ext.mk₀ ((freeSheafFunctor (Scheme.smallEtaleTopology Z)).map
        (toTop (obj θ C)))).comp ξ (zero_add 1) = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := exists_torsor (Scheme.smallEtaleTopology Z)
    (LocConstU.LC (X := Z) (coef ι)) ξ
  obtain ⟨S, _, _, _, _, x, hx⟩ := exists_faithfullyFlat_lifts θ (ι := ι) s
  obtain ⟨z, hz⟩ := exists_lifts_descAlg hx
  exact ⟨Cd hx, inferInstance, inferInstance, inferInstance, finite_descAlg _,
    faithfullyFlat_descAlg _, (hs (toTop _)).2 ⟨z, hz⟩⟩

end WeilConjectures.Etale.Torsor


