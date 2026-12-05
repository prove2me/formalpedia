-- Prove2me | Definitions.hex_d7.hex_40.Def_WeilConjectures_TraceFormula_ProjP1N
-- name    : WeilConjectures_TraceFormula_ProjP1N
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:03:26.740978+00:00
-- url     : https://prove2.me/theorems/d7403258-b7d0-51d6-8f47-207cd6bb9745
-- title:
--   Iterated projective lines over a scheme
-- statement:
--   `P1W W` $=\mathbb P^1_{\mathbb Z}\times W$ with its projection `π` (quasi-compact, quasi-separated, locally of finite type) and functorial `map` (a closed immersion for closed $b$); `P1N W N` is the $N$-fold iterate, with the same properties.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Iterated projective lines over a scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- The unique morphism to `Spec ℤ`. -/
abbrev toSZ (W : Scheme.{0}) : W ⟶ SZ := specULiftZIsTerminal.from W

/-- The projective line `ℙ¹_ℤ × W` over `W`. -/
abbrev P1W (W : Scheme.{0}) : Scheme.{0} := pullback (P1.π (ULift.{0} ℤ)) (toSZ W)

namespace P1W

variable (W : Scheme.{0})

/-- The projection `P1W W ⟶ W`. -/
abbrev π : P1W W ⟶ W := pullback.snd _ _

/-- The projection `P1W W ⟶ ℙ¹_ℤ`. -/
abbrev q : P1W W ⟶ P1 (ULift.{0} ℤ) := pullback.fst _ _

lemma isPullback : IsPullback (q W) (π W) (P1.π (ULift.{0} ℤ)) (toSZ W) :=
  IsPullback.of_hasPullback _ _

/-- The projection of `P1W W` is quasi-compact. Registered as an instance. -/
instance instQuasiCompactpi : QuasiCompact (π W) := by
  have : QuasiCompact (P1.π (ULift.{0} ℤ)) := inferInstance
  infer_instance

/-- The projection of `P1W W` is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedpi : QuasiSeparated (π W) := by
  have : QuasiSeparated (P1.π (ULift.{0} ℤ)) := inferInstance
  infer_instance

/-- The projection of `P1W W` is locally of finite type. Registered as an instance. -/
instance instLocallyOfFiniteTypepi : LocallyOfFiniteType (π W) := by
  have : LocallyOfFiniteType (P1.π (ULift.{0} ℤ)) := inferInstance
  infer_instance

variable {W} {W' : Scheme.{0}} (b : W' ⟶ W)

/-- The map `P1W W' ⟶ P1W W` induced by `b : W' ⟶ W`. -/
def map : P1W W' ⟶ P1W W :=
  pullback.lift (q W') (π W' ≫ b) (SZ_hom_ext _ _)

@[reassoc (attr := simp)]
lemma map_q : map b ≫ q W = q W' := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma map_π : map b ≫ π W = π W' ≫ b := pullback.lift_snd _ _ _

lemma isPullback_map : IsPullback (map b) (π W') (π W) b := by
  have hb := isPullback W'
  rw [← map_q b, SZ_hom_ext (toSZ W') (b ≫ toSZ W)] at hb
  exact IsPullback.of_right hb (map_π b) (isPullback W)

/-- `P1W.map b` is a closed immersion if `b` is. Registered as an instance. -/
instance instIsClosedImmersionMap [IsClosedImmersion b] : IsClosedImmersion (map b) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_map b).flip inferInstance

end P1W

/-- The `N`-fold iterated projective line over `W`. -/
def P1N (W : Scheme.{0}) : ℕ → Scheme.{0}
  | 0 => W
  | N + 1 => P1W (P1N W N)

namespace P1N

variable (W : Scheme.{0})

/-- The projection `P1N W N ⟶ W`. -/
def π : ∀ N, P1N W N ⟶ W
  | 0 => 𝟙 W
  | N + 1 => P1W.π (P1N W N) ≫ π N

/-- The projection of `P1N W N` is quasi-compact. Registered as an instance. -/
instance instQuasiCompactpi : ∀ N, QuasiCompact (π W N)
  | 0 => inferInstanceAs (QuasiCompact (𝟙 W))
  | N + 1 => by
    have := instQuasiCompactpi N
    exact inferInstanceAs (QuasiCompact (P1W.π (P1N W N) ≫ π W N))

/-- The projection of `P1N W N` is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedpi : ∀ N, QuasiSeparated (π W N)
  | 0 => inferInstanceAs (QuasiSeparated (𝟙 W))
  | N + 1 => by
    have := instQuasiSeparatedpi N
    exact inferInstanceAs (QuasiSeparated (P1W.π (P1N W N) ≫ π W N))

/-- The projection of `P1N W N` is locally of finite type. Registered as an instance. -/
instance instLocallyOfFiniteTypepi : ∀ N, LocallyOfFiniteType (π W N)
  | 0 => inferInstanceAs (LocallyOfFiniteType (𝟙 W))
  | N + 1 => by
    have := instLocallyOfFiniteTypepi N
    exact inferInstanceAs (LocallyOfFiniteType (P1W.π (P1N W N) ≫ π W N))

variable {W} {W' : Scheme.{0}} (b : W' ⟶ W)

/-- The map `P1N W' N ⟶ P1N W N` induced by `b : W' ⟶ W`. -/
def map : ∀ N, P1N W' N ⟶ P1N W N
  | 0 => b
  | N + 1 => P1W.map (map N)

/-- `P1N.map b N` is a closed immersion if `b` is. Registered as an instance. -/
instance instIsClosedImmersionMap [IsClosedImmersion b] : ∀ N, IsClosedImmersion (map b N)
  | 0 => inferInstanceAs (IsClosedImmersion b)
  | N + 1 => by
    have := instIsClosedImmersionMap N
    exact inferInstanceAs (IsClosedImmersion (P1W.map (map b N)))

end P1N

section OSh

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Spec (.of A))

end OSh

end WeilConjectures.TraceFormula.Proj


