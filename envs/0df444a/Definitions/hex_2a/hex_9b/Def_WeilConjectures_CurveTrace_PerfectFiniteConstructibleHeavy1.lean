-- Prove2me | Definitions.hex_2a.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteConstructibleHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectFiniteConstructibleHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:14.538131+00:00
-- url     : https://prove2.me/theorems/2a9bef11-509d-52a2-afc6-bb76424b7fcc
-- title:
--   Finite cohomology from finite local constancy on a dense open
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed. If $F$ is killed by $n$ invertible in $k$, finite locally constant on a nonempty open and with finite global sections at closed points, then $H^q(X,F)$ is finite (`finite_H_of_open_lcc`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.9 (tag 03SD): the statements of Situation 83.1 for $j_!G$, $G$ finite locally constant on a connected open, p. 155. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_bd.Def_WeilConjectures_CurveTrace_PerfectConstructibleOpen
import Theorems.hex_ca.hex_c1.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_closed_complement
import Theorems.hex_5b.hex_49.Thm_WeilConjectures_CurveTrace_finitePointSections_of_epi
import Theorems.hex_97.hex_b5.Thm_WeilConjectures_CurveTrace_finite_H_closed_finite_of_point_sections
import Theorems.hex_ac.hex_41.Thm_WeilConjectures_CurveTrace_finite_open_lcc
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite cohomology from finite local constancy on a dense open -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

include c in

theorem finite_H_of_open_lcc (F : SmallEtaleAbelianSheaf X)
    (U : X.Opens) (hU : Nonempty U)
    (hlcc : IsFiniteLocallyConstant ((smallEtalePullback U.ι).obj F))
    (hpt : FinitePointSections F)
    (n : ℕ) (hn : (n : k) ≠ 0) (hnF : n • 𝟙 F = 0) (q : ℕ) : Finite (F.H q) := by
  obtain ⟨Z, i, hi, hr, hf⟩ := WeilConjectures.CurveTrace.CurveExtension.exists_finite_closed_complement c U hU
  have := hi
  have := hf
  have hr' : Set.range (jCompl i) = Set.range U.ι := by
    change Set.range (openCompl i).ι = Set.range U.ι
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    change (Set.range i)ᶜ = (U : Set X)
    rw [hr, compl_compl]
  let e := IsOpenImmersion.isoOfRangeEq (jCompl i) U.ι hr'
  have hlcc' : IsFiniteLocallyConstant ((smallEtalePullback (jCompl i)).obj F) :=
    isFiniteLocallyConstant_pullback_of_fac e.hom U.ι
      (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _) hlcc
  have hrestr : IsFiniteLocallyConstant ((restr (jCompl i)).obj F) :=
    (isFiniteLocallyConstant_iso ((restrIsoPullback (jCompl i)).app F)).mpr hlcc'
  have hkill : n • 𝟙 ((restr (jCompl i)).obj F) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hnF, Functor.map_zero]
  have : Finite ((excisionComplex i F).X₁.H q) :=
    WeilConjectures.CurveTrace.finite_open_lcc c i n hn _ hrestr hkill q
  have hpt₃ : FinitePointSections (excisionComplex i F).X₃ :=
    @WeilConjectures.CurveTrace.finitePointSections_of_epi X k _ _ _ c _ F (excisionComplex i F).X₃
      (excisionComplex i F).g (WeilConjectures.Etale.excision_shortExact i F).epi_g hpt
  have : Finite ((excisionComplex i F).X₃.H q) :=
    WeilConjectures.CurveTrace.finite_H_closed_finite_of_point_sections c i _
      hpt₃ q
  exact finite_H_middle (WeilConjectures.Etale.excision_shortExact i F) q

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


