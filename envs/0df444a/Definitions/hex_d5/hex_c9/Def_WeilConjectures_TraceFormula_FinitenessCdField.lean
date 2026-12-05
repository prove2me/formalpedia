-- Prove2me | Definitions.hex_d5.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessCdField
-- name    : WeilConjectures_TraceFormula_FinitenessCdField
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:45.764355+00:00
-- url     : https://prove2.me/theorems/d5c9f929-89fa-5fce-b52d-2220459b7d42
-- title:
--   Locally constant sheaves on a field are trivialized by a Galois extension
-- statement:
--   For a field $K$ and a finite locally constant sheaf $N$ on $\operatorname{Spec}K$, there are a finite Galois $M/K$ and a finite abelian group $A$ with $N|_{\operatorname{Spec}M}$ isomorphic to the constant sheaf $A$ (`exists_galois_trivializing`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_ef.hex_16.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupInd
import Definitions.hex_1e.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessCdFieldSylow
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant sheaves on a field are trivialized by a Galois extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in

theorem exists_galois_trivializing (K : Type) [Field K] (N : SmallEtaleAbelianSheaf (SpecK K))
    (hN : IsFiniteLocallyConstant N) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (A : Ab.{1}) (_ : Finite (ToType A)), Nonempty ((restr (jM K M)).obj N ≅ LC A) := by
  obtain ⟨P⟩ := hN
  obtain ⟨j, y, -⟩ := P.cover.exists_eq (⟨⊥, Ideal.isPrime_bot⟩ : SpecK K)
  have hj : AlgebraicGeometry.Etale (P.cover.f j) := P.cover.map_prop j
  let W : (SpecK K).Etale := Scheme.Etale.mk (P.cover.f j)
  obtain ⟨M', iF, iA, iA', iT, iFD, iFD', iS, iS', φ, -⟩ :=
    exists_field_point K K W ((etaleObjSelfIsTerminal K).from W) y
  clear iS' iFD' iT iA'
  obtain ⟨M, _, _, _, _, _, hM⟩ := exists_galois_closure K M'
  have : Algebra.IsSeparable M' M := Algebra.isSeparable_tower_top_of_isSeparable K M' M
  have : FiniteDimensional M' M := FiniteDimensional.right K M' M
  let t : SpecK M ⟶ P.cover.X j := (etaleHom K M' M).left ≫ φ.left
  have ht : jM K M = t ≫ P.cover.f j := by
    have h1 : φ.left ≫ P.cover.f j = (etaleObj K M').hom := MorphismProperty.Over.w φ
    have h2 : (etaleHom K M' M).left ≫ (etaleObj K M').hom = (etaleObj K M).hom :=
      MorphismProperty.Over.w (etaleHom K M' M)
    change (etaleObj K M).hom = ((etaleHom K M' M).left ≫ φ.left) ≫ P.cover.f j
    rw [Category.assoc, h1, h2]
  let A := P.coefficient j
  have : Finite (ToType A) := P.coefficient_finite j
  refine ⟨M, inferInstance, inferInstance, inferInstance, hM, A, this, ⟨?_⟩⟩
  exact (restrIsoPullback (jM K M)).app N ≪≫ eqToIso (by rw [ht]) ≪≫
    (smallEtalePullbackComp t (P.cover.f j)).app N ≪≫
    (smallEtalePullback t).mapIso (P.pullbackIso j) ≪≫
    (smallEtalePullbackConstantIso t).app A ≪≫ constIsoLC A

end WeilConjectures.TraceFormula.Finiteness


