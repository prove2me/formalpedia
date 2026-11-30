-- Prove2me | Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
-- name    : Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:10.632588+00:00
-- url     : https://prove2.me/theorems/5e5c5c1c-673c-52b5-b386-6bb501ba7300
-- title:
--   Not Run Ties Zero Steps
-- statement:
--   Definitions and structural lemmas for Not Run Ties Zero Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
section General
variable (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) [StarRing (𝓞 D.host.E)]
    {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
    [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
    {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
def retie (O : OnObj S P oc) (ι : Bs.J → ℕ) : OnObj S P oc :=
  { O with
    E := fun v j => EAt (Xo := T.Q.Xo (ι j)) (c := T.Q.c) (LL := K) (depOf T EX Tp hK) v (ι j)
    σ := fun _ j => sigAt (Dw := T.Q.Dw (ι j)) (H := T.Q.H) (LL := K) (depOf T EX Tp hK) (ι j)
    nnK := fun j => nnKAt (H := T.Q.H) (LL := K) (depOf T EX Tp hK) (ι j)
    T := Tp.TO
    g1 := D.host.g 0
    g2 := D.host.g 1
    q1 := D.host.q
    dd := D.host.d
    sm := D.host.small
    k := D.R.k
    m := D.R.m
    f := D.R.f
    x := L.sc.x
    eps := L.sc.eps
    Sc := L.Sc
    eta := L.etaSz
    bp := L.sc.b'
    X2 := L.sc.X'' D.R.n
    vd := vd2 D
    wt := fun _ => 2 * (D.R.f : ℝ) * L.sc.b
    th := fun l => Formalism.UnitaryBoundIntegral.thl D.R.k l
    ad := fun _ => 0
    DF := ((Finset.univ.sup fun j : Bs.J => WeightAlgebra.DF (lR Tp hK (ι j)) : ℕ) : ℝ) }
variable {T EX Tp hK} {O : OnObj S P oc} {ι : Bs.J → ℕ}
end General
def intMap (T : Core D) : 𝓞 T.Q.c.F →+* 𝓞 D.what₂.LL :=
  (D.what₂.OtoLL.comp T.Q.eO.toRingHom).codRestrict (integralClosure ℤ D.what₂.LL) fun x =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).map (D.what₂.OtoLL.comp T.Q.eO.toRingHom).toIntAlgHom
def hostMap (D : D7) : 𝓞 D.host.E →+* D.what₂.LL := D.embE.comp (algebraMap (𝓞 D.host.E) D.host.E)
theorem intMap_integral (T : Core D) :
    letI := (intMap T).toAlgebra
    Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 D.what₂.LL) := by
  letI := (intMap T).toAlgebra
  exact Algebra.IsIntegral.tower_top (R := ℤ)
end GlobalTheory.RunDepth.Model


