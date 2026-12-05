-- Prove2me | Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:03.9835+00:00
-- url     : https://prove2.me/theorems/2d310731-d527-55ce-a0b4-644a7128f615
-- title:
--   Generic local constancy of a finite pushforward
-- statement:
--   Under the same hypotheses, for $R\to B$ finite of reduced rings, $R$ noetherian, a minimal prime $p$ and $G$ finite locally constant on $\operatorname{Spec}B$, there is $s\notin p$ with the pushforward of $G$ finite locally constant over $D(s)$ (`exists_open_lcc_of_lcc`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_e0.hex_90.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy2
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic local constancy of a finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000 in

theorem exists_open_lcc_of_lcc (hrad : RadicialPushforwardHyp.{u})
    (hsep : GenericSepFactorHyp.{u}) (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsNoetherianRing R] [IsReduced R] [IsReduced B] [Module.Finite R B] (p : Ideal R)
    (hp : p ∈ minimalPrimes R) {G : SmallEtaleAbelianSheaf (Spec (.of B))}
    (hG : IsFiniteLocallyConstant G) :
    ∃ s ∉ p, IsFiniteLocallyConstant
      ((smallEtalePullback (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))))).obj
        ((smallEtalePushforward (Spec.map (CommRingCat.ofHom (algebraMap R B)))).obj G)) := by
  obtain ⟨s, hs, C, α, β, hαf, hαe, hβ, hαβ⟩ := hsep R B p hp
  refine ⟨s, hs, ?_⟩
  refine (isFiniteLocallyConstant_iso
    (pullbackPushforwardSpecTensor R (Localization.Away s) B G)).mpr ?_
  set H := (smallEtalePullback (Spec.map (CommRingCat.ofHom (S := Localization.Away s ⊗[R] B)
    (Algebra.TensorProduct.includeRight.toRingHom)))).obj G
  have hH : IsFiniteLocallyConstant H := isFiniteLocallyConstant_pullback _ hG
  have e : Spec.map (CommRingCat.ofHom (S := Localization.Away s ⊗[R] B)
      Algebra.TensorProduct.includeLeftRingHom) = Spec.map β ≫ Spec.map α := by
    rw [← Spec.map_comp, hαβ]
  rw [e]
  refine (isFiniteLocallyConstant_iso ((smallEtalePushforwardComp _ _).app H)).mp ?_
  have hβH : IsFiniteLocallyConstant ((smallEtalePushforward (Spec.map β)).obj H) := by
    rcases hβ with hb | hb
    · have : IsIso β := (ConcreteCategory.isIso_iff_bijective β).mpr hb
      exact isFiniteLocallyConstant_pushforward_isIso _ hH
    · exact hrad _ _ β hb H hH
  have : IsFinite (Spec.map α) := (IsFinite.SpecMap_iff _).mpr hαf
  have : AlgebraicGeometry.Etale (Spec.map α) := HasRingHomProperty.Spec_iff.mpr hαe
  exact isFiniteLocallyConstant_pushforward_finiteEtale (Spec.map α) hβH

end WeilConjectures.TraceFormula.Finiteness


