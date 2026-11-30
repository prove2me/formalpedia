-- Prove2me | Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:39:50.366653+00:00
-- url     : https://prove2.me/theorems/3215b894-48d9-5dfb-bc16-8e8e87a45fe8
-- title:
--   Sections Power Twist Basis Stable Base Change
-- statement:
--   Definitions and structural lemmas for Sections Power Twist Basis Stable Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SectionsPowerTwistBasisStableBaseChange.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb gm_div mem_pull LBIso Good val sval FormEq exists_sec exists_gen pullMulSec sval_pullMulSec
  val_pull val_inv exists_chart trF gen_chartPull chartPullId)
open GlobalTheory.AbLaw.SecBC
noncomputable section
namespace GlobalTheory.TwistBC
section General
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
def Comb {M : LB Y} {m : ℕ} (s : LB.Sec M) (a : Fin m → Γ(Y, ⊤)) (b : Fin m → LB.Sec M) : Prop :=
  ∀ j, s.f j = ∑ i, rs Y le_top (a i) * (b i).f j
def chartQuot (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ) :
    ChartPull (LB.div (LB.LinComb L φ' ε') (LB.LinComb L φ ε))
      (LB.LinComb L (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k)) (𝟙 Y) :=
  have le : ∀ p : (K' → L.ι) × (K → L.ι), LB.wchart L φ' p.1 ⊓ LB.wchart L φ p.2 ≤
      LB.wchart L (Sum.elim φ' φ) (Sum.elim p.1 p.2) := fun p y hy => Set.mem_iInter.2 fun k => by
    rcases k with k | k
    exacts [Set.mem_iInter.1 hy.1 k, Set.mem_iInter.1 hy.2 k]
  { idx := fun p => Sum.elim p.1 p.2
    le := le
    g := fun y p q hp hq => by
      refine (gm_div _ _ (𝟙 Y) y p q ⟨hp, hq⟩).trans (Eq.trans ?_
        (gm_linComb L _ _ (𝟙 Y) y _ _ (le p hp) (le q hq)).symm)
      refine (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L φ' ε' (𝟙 Y) y p.1 q.1 hp.1 hq.1)
        (gm_linComb L φ ε (𝟙 Y) y p.2 q.2 hp.2 hq.2)).trans ?_
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
      rfl }
def chartTwice (L : LB X) (a : Y ⟶ X) (b : Y' ⟶ Y) (c : Y' ⟶ X) (h : c = b ≫ a) :
    ChartPull ((L.pull a).pull b) (L.pull c) (𝟙 Y') :=
  have le : ∀ J : PUnit → PUnit → L.ι, ((L.pull a).pull b).U J ≤ (L.pull c).U (J PUnit.unit) := fun J y hy => by
    subst h
    exact (mem_pull (L := L) (F := b ≫ a)).2 ((mem_pull (L := L) (F := a)).1 ((mem_pull (L := L.pull a)).1 hy))
  { idx := fun J => J PUnit.unit
    le := le
    g := fun y J J' hj hj' => by
      refine (gm_pull_g (L.pull a) b (𝟙 Y') y J J' hj hj').trans ((gm_pull_g L a _ y _ _
        ((mem_pull (L := L.pull a)).1 hj) ((mem_pull (L := L.pull a)).1 hj')).trans
        (Eq.trans ?_ (gm_pull_g L c (𝟙 Y') y _ _ (le J hj) (le J' hj')).symm))
      subst h
      rfl }
variable {ψ : K' → (Y ⟶ X)} {ε' : K' → ℤ} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {τ σ : Y ⟶ Y}
  (u : LB.Gen (LB.LinComb L (Sum.elim ψ fun k => τ ≫ φ k) (Sum.elim ε' fun k => -ε k)))
def Tr (s' : LB.Sec (LB.LinComb L ψ ε')) (s : LB.Sec (LB.LinComb L φ ε)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J → sval s' r z J = sval s (r ≫ τ) z J * (val u r z J).val
end General
section Fibre
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {T : Over S}
def trEnd (d : T ⟶ A) : T ⊗ A ⟶ T ⊗ A := lift (fst T A) (translPt A d)
variable {L : LB A.left} {K' : Type} [Fintype K'] {ψ : K' → ((T ⊗ A).left ⟶ A.left)} {ε' : K' → ℤ} {n : ℤ}
  {d : T ⟶ A}
end Fibre
section Complex
variable {X X' Y : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] {φ : K → (X ⟶ Y)} {ε : K → ℤ} {R : Type} [CommRing R]
  {f : X ⟶ Spec (CommRingCat.of R)} {F : Perf f (LB.LinComb L φ ε)}
def cstTop (f : X ⟶ Spec (CommRingCat.of R)) : R →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
end Complex
section Twist
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (k : ℕ) (α : D.X)
end Twist
end GlobalTheory.TwistBC


