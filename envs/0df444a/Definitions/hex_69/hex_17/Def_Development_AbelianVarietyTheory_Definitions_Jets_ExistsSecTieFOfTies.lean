-- Prove2me | Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
-- name    : Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:19:13.606584+00:00
-- url     : https://prove2.me/theorems/69176912-de2a-5f42-aa3f-1b152d5444ba
-- title:
--   Exists Sec Tie FOf Ties
-- statement:
--   Definitions and structural lemmas for Exists Sec Tie FOf Ties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/ExistsSecTieFOfTies.lean

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_1b.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algStatement
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3d.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IsMixedOver
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd IsMixedOver)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtTie
section Cast
variable {X Y : Scheme.{0}}
def isoCast {L L' : LB X} (h : L = L') {M : LB Y} (f : Y ⟶ X) (w : LB.Iso M (L.pull f)) : LB.Iso M (L'.pull f) := h ▸ w
end Cast
section End
variable {X : Scheme.{0}} (A : Over X) [GrpObj A] [IsCommMonObj A] (L : RigLB A)
abbrev endOver (T : Over X) (φ : A ⟶ A) : T ⊗ A ⟶ T ⊗ A := endT A T φ
def IsNormPull (φ : A ⟶ A) (a b : ℤ) {T : Over X} (s : LB.Sec (LPow A L.L b T)) (s' : LB.Sec (LPow A L.L a T)) : Prop :=
  ∃ (α₀ : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a, -b]))
    (α : LB.Gen (LB.LinComb L.L (K := Fin 2) ![(snd T A).left, (snd T A ≫ φ).left] ![a, -b])),
    α₀.IsGen ∧ IsNormEnd A L φ a b α₀ ∧
    LB.Gen.Corr L.L _ _ _ _ α (LB.pullGen L.L _ _ α₀ (snd T A).left) ∧
    IsTwistPull A L.L (endT A T φ) (snd T A ≫ φ) (lift_snd _ _) a b α s s'
def IsSymAct (N : ℕ) {T : Over X} (b : T ⟶ A) (s s' : LB.Sec (LPow A L.L (N : ℤ) T)) : Prop :=
  b ^ N = 1 ∧ ∃ U : ThetaGrp A L.L (N : ℤ) T, SymLift A L.L (N : ℤ) N b U ∧ IsActOf A L.L (N : ℤ) U s s'
def IsTransPull (φ : A ⟶ A) (N : ℕ) {T : Over X} (s : LB.Sec (LPow A L.L 1 T)) (b : T ⟶ A)
    (hh : LB.Sec (LPow A L.L (N : ℤ) T)) : Prop :=
  ∃ h₁ : LB.Sec (LPow A L.L (N : ℤ) T), IsNormPull A L φ (N : ℤ) 1 s h₁ ∧ IsSymAct A L N b h₁ hh
end End
section Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {T : CDVR} {io : c.F →+* T.Fr} {y : letI := io.toAlgebra; FrPt Xo c T.Fr}
  (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G)
  (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X)
def PtTieF (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) : Prop :=
  ∃ r : Sp F ⟶ I.t'.G.left, r ≫ I.t'.G.hom = spMap (algebraMap T.Fr F) ∧ r ≫ I.m1.φ = b.left ∧
    r ≫ I.m2.φ = (x ≫ P.U.gen.inv).left ≫ pullback.fst I.G.G.hom (jK T.V)
def SecTieF (q : ℕ) (σ : P.U.toUnifPre.SecGF F q)
    (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) : Prop :=
  xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) ∧
  ∀ (Z : Scheme.{0}) (r : Z ⟶ I.t'.G.left) (zG : Z ⟶ (UnifPre.GF (R := T.V) (G := I.G.G) F).left)
    (zU : Z ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left),
    zG ≫ UnifPre.gFK (R := T.V) (G := I.G.G) F = r ≫ I.m2.φ →
    zU ≫ (snd (ptO Xo xF) Xo.univ.t.G).left = r ≫ I.m1.φ →
    zG ≫ (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left = zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left →
    zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom →
    ∀ (z : Z) (J₁ : (Z ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι) (J₂ : (Z ⟶ I.G.G.left) → P.U.LG.L.ι) (j' : I.t'.PP.L.ι),
      Good Xo.univ.t.PP.L z J₁ → Good P.U.LG.L z J₂ → r z ∈ I.t'.PP.L.U j' →
      sval σ zG z J₂ * ((gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j').val) ^ q =
        sval hh zU z J₁ *
          ((gv (isoCast (congrArg RigLB.L P.bundle).symm I.m2.φ I.w2) r z (fun _ => J₂ (r ≫ I.m2.φ)) j').val) ^ q
variable {I P F xF}
variable (I P)
end Comparison₂
section Num
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
def nrm (Dw : Datum H) (c : Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) (α : 𝓞 E) : c.F :=
  ∏ τ : E →+* ℂ, embK c τ α ^ (∑ i : Fin (Dw.mult τ), a (τ, i))
def SplitsIn (E : Type) [Field E] [NumberField E] (g : ℕ) : Prop :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(g : 𝓞 E)})).card = Module.finrank ℚ E ∧
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(g : 𝓞 E)})).Nodup
def ShortBasis {X : Type} [AddCommGroup X] (Q : X → ℤ) (r : ℕ) (Φ M0 : ℝ) : Prop :=
  0 ≤ Φ ∧ ∃ b : Module.Basis (Fin r) ℤ X, (∀ j, (Q (b j) : ℝ) ≤ Φ) ∧
    ∀ j z, |((Q (b j + z) - Q (b j) - Q z : ℤ) : ℝ)| ≤ M0 * Q z
end Num
section Run
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons IsDedekindDomain
def rr0 (D : D7) : ℝ :=
  (|(NumberField.discr D.host.E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ D.host.E)) / (2 * Module.finrank ℚ D.host.E)
def RunNum (D : D7) {j : ℕ} (w : WeightFamilies.Wt D j) (c : ℝ) : Prop :=
  w.LastPos ∧ 2 * D.R.f * D.R.r ≤ w.n ∧ (∀ i, 4 * WeightAlgebra.DF w + 4 ≤ D.host.g i) ∧ 0 ≤ c ∧
    (j < D.R.m → ∀ i, (WeightAlgebra.DF w : ℝ) * (2 * Real.sqrt (2 * D.R.f * D.R.m)) < (D.host.g i : ℝ) ∧
      rr0 D * ((2 * D.R.f * D.R.m : ℝ) ^ 4 * w.n + 2 * (2 * D.R.f * D.R.m : ℝ) ^ 3) * (WeightAlgebra.DF w : ℝ) ^ 2 / (D.host.g i : ℝ) ≤ c)
variable {D : D7}
def Oriented (T : Top D) (EX : ErrX D) : Prop := ∀ i, T.Q.l.Mb ≤ Ideal.span {piBarO EX i}
def nuWt (T : Top D) {j : ℕ} (w : WeightFamilies.Wt D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) : ℝ :=
  letI := T.Q.H.starRing
  (nuW (T.Q.Xo j) T.Q.c la T.Q.l.M (wtA w) w.n).toReal / (ramOverZ la : ℝ)
def sWt (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) {j : ℕ} (w : WeightFamilies.Wt D j) : 𝓞 B.KO :=
  nnW B hinj EX w * (pPow D (c2 D w) (cHalf w) (cHalf w) : 𝓞 B.KO)
end Run
end GlobalTheory.PtTie


