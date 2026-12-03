-- Prove2me | Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:02:35.009379+00:00
-- url     : https://prove2.me/theorems/0e2d169f-16a4-514d-b634-32c9347d6a47
-- title:
--   Mem Sub Pts Cut Base Change Iff
-- statement:
--   Definitions and structural lemmas for Mem Sub Pts Cut Base Change Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSubPtsCutBaseChangeIff.lean

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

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
namespace GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal)
def ptOf {K : Type} [Field K] {Y : Scheme.{0}} (x : Sp K ⟶ Y) : Y := x (IsLocalRing.closedPoint K)
def resPt {Y : Scheme.{0}} (y : Y) : Sp (Y.residueField y) ⟶ Y := Y.fromSpecResidueField y
def cutIdeal {Y : Scheme.{0}} {L : LB Y} (hL : L.IsLB) {ι : Type} (s : ι → L.Sec) : Y.IdealSheafData :=
  ⨆ i, secIdeal hL (s i)
structure LinSys (k : Type) [Field k] where

  Y : Scheme.{0}

  str : Y ⟶ Sp k

  D : ℕ

  L : LB Y

  isLB : L.IsLB

  N : ℕ

  b : Fin N → L.Sec
namespace LinSys
variable {k : Type} [Field k] (S : LinSys k)
instance algebraΓ : Algebra k Γ(S.Y, ⊤) := algebraΓOfHom S.str
structure IsVariety : Prop where

  smooth : SmoothOfRelativeDimension S.D S.str

  proj : IsProjOver S.str

  conn : GeometricallyConnected S.str

  one_le : 1 ≤ S.D
def comb (u : Fin S.N → k) : S.L.Sec := ∑ j, algebraMap k Γ(S.Y, ⊤) (u j) • S.b j
def Indep : Prop := ∀ u, S.comb u = 0 → u = 0
def BasePointFree : Prop := ⨆ j, nonzeroLocus (S.b j) = ⊤
def del : ℤ := topSelfIntersection k S.L S.D
abbrev PtOver {K : Type} [Field K] (φ : k →+* K) : Type := PtsOver S.str (spMap φ)
abbrev Pt (K : Type) [Field K] [Algebra k K] : Type := S.PtOver (algebraMap k K)
def chartAt (y : S.Y) : S.L.ι := (exists_chart S.isLB y).choose
section Values
variable {K K' : Type} [Field K] [Field K'] (x : Sp K ⟶ S.Y)
def val (s : S.L.Sec) : K := valR x (S.L.U (S.chartAt (ptOf x))) (s.f _)
def powVal {m : ℤ} (s : (lbZPow S.L m).Sec) : K := valR x (S.L.U (S.chartAt (ptOf x))) (zfun s _)
def coords : Fin S.N → K := fun j => S.val x (S.b j)
def baseHom : k →+* K := (Spec.preimage (x ≫ S.str)).hom
end Values
def form {d : ℕ} {g : MvPolynomial (Fin S.N) k} (hg : g.IsHomogeneous d) : (lbPow S.L d).Sec :=
  Twist.formSec S.b (mem_polyGrading_natCast.2 hg)
def imageIdeal : Ideal (MvPolynomial (Fin S.N) k) :=
  Ideal.span {g | ∃ (d : ℕ) (hg : g.IsHomogeneous d), S.form hg = 0}
def SameImage (y y' : S.Y) : Prop :=
  ∀ (d : ℕ) (g : MvPolynomial (Fin S.N) k) (hg : g.IsHomogeneous d),
    y ∈ nonzeroLocus (S.form hg) ↔ y' ∈ nonzeroLocus (S.form hg)
def Contracts (C : Set S.Y) : Prop := ∀ y ∈ C, ∀ y' ∈ C, S.SameImage y y'
def NoContract (bd : Set S.Y) : Prop :=
  ∀ C : Set S.Y, IsClosed C → IsIrreducible C → topologicalKrullDim C = 1 → Disjoint C bd → ¬ S.Contracts C
def ratioField {K : Type} [Field K] (x : Sp K ⟶ S.Y) : Subfield K :=
  Subfield.closure (Set.range (S.baseHom x) ∪ {r | ∃ i j, r = S.coords x i / S.coords x j})
def Birational : Prop := ∃ η : S.Y, IsGenericPoint η Set.univ ∧ S.ratioField (resPt η) = ⊤
def InjOnPts {K : Type} [Field K] [Algebra k K] (P : Set (S.Pt K)) : Prop :=
  ∀ x ∈ P, ∀ x' ∈ P, ∀ c : K, c ≠ 0 → S.coords x'.1 = c • S.coords x.1 → x = x'
section BaseChange
variable (E : Type) [Field E] [Algebra k E]
def baseChange : LinSys E where
  Y := pullback S.str (spMap (algebraMap k E))
  str := pullback.snd _ _
  D := S.D
  L := S.L.pull (pullback.fst _ _)
  isLB := LB.isLB_pull S.isLB _
  N := S.N
  b j := secPull (S.b j) _
def bcFst : (S.baseChange E).Y ⟶ S.Y := pullback.fst _ _
theorem isPullback_baseChange :
    IsPullback (S.bcFst E) (S.baseChange E).str S.str (spMap (algebraMap k E)) := IsPullback.of_hasPullback _ _
variable {S E} in

def toBase {Ω : Type} [Field Ω] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω] (x : (S.baseChange E).Pt Ω) :
    S.Pt Ω :=
  ⟨x.1 ≫ S.bcFst E, by
    rw [Category.assoc, (S.isPullback_baseChange E).w, ← Category.assoc, x.2, IsScalarTower.algebraMap_eq k E Ω, ← Spec.map_comp]
    rfl⟩
variable {S} in

theorem IsVariety.baseChange (h : S.IsVariety) : (S.baseChange E).IsVariety := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} S.D
  have := h.conn
  exact ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension S.D) (S.isPullback_baseChange E) h.smooth,
    ProjSpace.isProjOver_pullback_snd _ h.proj,
    inferInstanceAs (GeometricallyConnected (pullback.snd _ _)), h.one_le⟩
variable {S} in

theorem BasePointFree.baseChange (h : S.BasePointFree) : (S.baseChange E).BasePointFree :=
  top_le_iff.1 fun y _ => by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (h.ge (Set.mem_univ (S.bcFst E y)))
    exact Opens.mem_iSup.2 ⟨j, (nonzeroLocus_secPull (S.b j) _).ge hj⟩
end BaseChange
def cut {ι : Type} (s : ι → Fin S.N → k) : S.Y.IdealSheafData := cutIdeal S.isLB fun i => S.comb (s i)
def IsFiniteSub (I : S.Y.IdealSheafData) : Prop := IsFinite (I.subschemeι ≫ S.str)
structure IsFiniteEtaleSub (I : S.Y.IdealSheafData) : Prop where

  finite : S.IsFiniteSub I

  etale : Etale (I.subschemeι ≫ S.str)
def subPts (I : S.Y.IdealSheafData) (Ω : Type) [Field Ω] [Algebra k Ω] : Set (S.Pt Ω) :=
  {x | ∃ z : Sp Ω ⟶ I.subscheme, z ≫ I.subschemeι = x.1}
end LinSys
end GlobalTheory.Adelic


