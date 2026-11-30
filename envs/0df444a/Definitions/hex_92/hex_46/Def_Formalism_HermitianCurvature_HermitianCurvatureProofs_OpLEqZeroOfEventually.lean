-- Prove2me | Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:23:46.483549+00:00
-- url     : https://prove2.me/theorems/9246e3c2-be4d-59be-bdb0-cebab1010987
-- title:
--   Op LEq Zero Of Eventually
-- statement:
--   Definitions and structural lemmas for Op LEq Zero Of Eventually, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpLEqZeroOfEventually.lean

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Loc
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
def VanOut (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (K : Set (Mx k r)) : Prop :=
  ∀ g ∈ Glev k r (Fin.last r), g ∉ K → (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0
def LCptAt (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) : Prop :=
  ∃ U : Set (Fin r → ℂ), IsOpen U ∧ c ∈ U ∧ ∃ K : Set (Mx k r), IsCompact K ∧ K ⊆ {g | 0 < GGl k r z z' g} ∧
    ∀ c' ∈ U, VanOut Φ c' K
variable (k r z z' π π') in

def lcSub : Submodule ℂ (RadSp k r z z' π π') where
  carrier := {Φ | ∀ c ∈ OmX r, LCptAt Φ c}
  zero_mem' := fun c _ => ⟨Set.univ, isOpen_univ, trivial, ∅, isCompact_empty, Set.empty_subset _,
    fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    intro Φ Ψ hΦ hΨ c hc
    obtain ⟨U1, hU1, hc1, K1, h1c, h1G, h10⟩ := hΦ c hc
    obtain ⟨U2, hU2, hc2, K2, h2c, h2G, h20⟩ := hΨ c hc
    refine ⟨U1 ∩ U2, hU1.inter hU2, ⟨hc1, hc2⟩, K1 ∪ K2, h1c.union h2c, Set.union_subset h1G h2G,
      fun c' hc' g hg hgK => ?_⟩
    show (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g + (Ψ : Fn k r (Wq →L[ℂ] Wp)) c' g = 0
    rw [h10 c' hc'.1 g hg (fun h => hgK (Or.inl h)), h20 c' hc'.2 g hg (fun h => hgK (Or.inr h)), add_zero]
  smul_mem' := by
    intro a Φ hΦ c hc
    obtain ⟨U, hU, hcU, K, hKc, hKG, hK0⟩ := hΦ c hc
    refine ⟨U, hU, hcU, K, hKc, hKG, fun c' hc' g hg hgK => ?_⟩
    show a • (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g = 0
    rw [hK0 c' hc' g hg hgK, smul_zero]
end Loc
section Alg
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Alg
section Classes
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
variable {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r}
  {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ} {D : B.RealPlaceData P.k P.r Wp Wq}
end Classes
def JFCptLocAll : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (D : B.RealPlaceData P.k P.r Wp Wq) (F : Mx P.k P.r → (Wq →L[ℂ] Wp))
    (Φ : RadSp P.k P.r z z' π π'),
    IsPlace P z z' π π' → D.z = z → D.z' = z' → D.π = π → D.π' = π' → JFOKCpt P z z' F →
    IsRadJF P z z' π π' D F Φ → Φ ∈ lcSub P.k P.r z z' π π'
end Formalism.FourierDecayAlt.P5.HerC


