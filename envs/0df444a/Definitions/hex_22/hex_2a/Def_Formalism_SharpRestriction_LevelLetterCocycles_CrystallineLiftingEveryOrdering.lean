-- Prove2me | Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:04:17.395912+00:00
-- url     : https://prove2.me/theorems/222aa0bd-4694-5f8f-a3d0-edf8559d7053
-- title:
--   Crystalline Lifting Every Ordering
-- statement:
--   Definitions and structural lemmas for Crystalline Lifting Every Ordering, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingEveryOrdering.lean

import Definitions.hex_17.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtOf
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Definitions.hex_2b.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusCocycleOfRhoData
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Theorems.hex_c0.hex_63.Thm_Formalism_ExponentWindows_E_Prim_GU_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
structure BrData2 (hR : Ring9 W) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) where
  C₁ : Coord W (baseIdOf hR) T₁
  C₂ : Coord W (baseIdOf hR) T₂
  C₀ : Coord W (baseIdOf hR) W.one
  h : CoordHom C₁ C₂ F
  e₀ : C₀.V
  Ks : ℕ → Type
  [ksRing : ∀ s, CommRing (Ks s)]
  [ksAlg : ∀ s, Algebra LL (Ks s)]
  Δ : Type
attribute [instance] BrData2.ksRing BrData2.ksAlg
structure BrProps2 {hR : Ring9 W} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L}
    (D : BrData2 hR T₁ T₂ F) (e : W.DD W.one) (Cu : Formalism.ExponentWindows.E.Cuts n) (kd : ZMod n → Formalism.ExponentWindows.Kind)
    (bb : ZMod n → ℕ) (j g G₀ Sz η hh : ℕ) : Prop where

  he₀ : ∀ i, D.C₀.t i D.e₀ = (letE i : LetA O n) • e

  arcs : ∀ ϖ : O, Irreducible ϖ → ∀ c ∈ Cu.cuts, Formalism.ExponentWindows.E.FinalArc (latHomOf D.h) c (Cu.ell c)
    (Formalism.ExponentWindows.E.HArc g G₀ Sz η kd bb c) LL D.Ks D.Δ ϖ (W.χΓ W.gam) j
    (Formalism.ExponentWindows.E.parM (baseIdOf hR).Bs.ℓ hh g) g G₀ Sz η (Formalism.ExponentWindows.E.kindAt kd c)
    (Formalism.ExponentWindows.E.sizeAt bb c)
variable [Fintype (K →ₐ[Qp] LL)]
def Realised2 (hR : Ring9 W) (e : W.DD W.one) : Prop :=
  ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L),
    GoodCoeffs (K := K) (Qp := Qp) (LL := LL) (O := O) (V := T₁.V) →
    CrysLat PD T₁ → CrysLat PD T₂ → F.Onto →
    ∀ (j Gp S η h : ℕ) (ty : ZMod n → LT) (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ)
      (hC : CutsOK n j ty cuts arcLen),
      KindJumps PD T₁ W.emb Gp S η ty →
      (∀ τ : K →ₐ[Qp] LL, JumpsInV PD T₁.ρ τ (Set.Icc (-(h : ℤ)) h)) →
      gPar Gp S η ≤ h → SizesOK (gPar Gp S η) S h ty → ThickLe2 ty cuts arcLen →
      ∃ D : BrData2 hR T₁ T₂ F,
        BrProps2 D e (cutsOf hC) (kdOf ty) (bbOf ty) j (gPar Gp S η) Gp S η h
variable (W) in

structure BrHyp2 (Cc : ℝ) : Prop where

  s_one : W.s = 1

  unram : Function.Bijective (algebraMap K₀ K)

  five_le : 5 ≤ PD.p

  P5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W

  P6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W

  P9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W

  herr : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexFirstProperty W

  wx : Formalism.MainNotions.LiftingTheory.coreWX W

  wr : Formalism.MainNotions.LiftingTheory.coreWR W Cc

  tools : ToolsAlg W

  f1 : F1 W

  f2 : F2 W

  hodge : HodgeExact PD LL O

  valRing : ValRing O v

  complete : IsAdicComplete (Ideal.span {(((PD.p : ℕ) : O))}) O

  real : ∃ e : W.DD W.one, UnitGen W e ∧ BKExt W e ∧ ∀ hR : Ring9 W, Realised2 hR e
end Formalism.MainNotions.WachCoordinates.Br


