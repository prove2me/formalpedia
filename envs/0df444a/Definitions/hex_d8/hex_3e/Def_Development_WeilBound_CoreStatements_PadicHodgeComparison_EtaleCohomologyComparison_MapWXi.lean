-- Prove2me | Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:43:15.527954+00:00
-- url     : https://prove2.me/theorems/d83efa62-73af-5b52-9e00-e3a252533c2d
-- title:
--   Map WXi
-- statement:
--   Definitions and structural lemmas for Map WXi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/MapWXi.lean

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable (l : ℕ) [Fact l.Prime]
abbrev OC : Type := ↥(normInteger ℂ_[l])
abbrev Ob : Type := PreTilt (OC l) l
def xi0 : AInf ℂ_[l] l := (l : AInf ℂ_[l] l) - WittVector.teichmuller l (pFlat l)
structure PAlg : Type 1 where
  A : Type
  [ring : CommRing A]
  s : Ob l →+* A
  perf : PerfectRing A l
  compl : IsAdicComplete (Ideal.span {s (pFlat l)}) A
  tf : s (pFlat l) ∈ nonZeroDivisors A
attribute [instance] PAlg.ring PAlg.perf
variable {l}
namespace PAlg
@[ext] structure Hom (A B : PAlg l) where
  f : A.A →+* B.A
  comm : f.comp A.s = B.s
instance : Category (PAlg l) where
  Hom := Hom
  id A := ⟨RingHom.id _, RingHom.id_comp _⟩
  comp f g := ⟨g.f.comp f.f, by rw [RingHom.comp_assoc, f.comm, g.comm]⟩
variable (A : PAlg l)
def pi : A.A := A.s (pFlat l)
def AIC : Prop := ∀ P : Polynomial A.A, P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x
def VAL : Prop := ∀ f g : A.A, (∃ N : ℕ, A.pi ^ N ∈ Ideal.span {f, g}) →
  ∃ e : A.A, IsIdempotentElem e ∧ e * f ∈ Ideal.span {g} ∧ (1 - e) * g ∈ Ideal.span {f}
def IsTest : Prop := A.AIC ∧ A.VAL
abbrev W : Type := WittVector l A.A
def sW : AInf ℂ_[l] l →+* A.W := WittVector.map A.s
def xi : A.W := A.sW (xi0 l)
def U : Type := A.W ⧸ Ideal.span {A.xi}
instance : CommRing A.U := inferInstanceAs (CommRing (A.W ⧸ Ideal.span {A.xi}))
def th : A.W →+* A.U := Ideal.Quotient.mk _
abbrev Ug : Type := Localization.Away (l : A.U)
def Acr0 : Subalgebra A.W (Localization.Away (l : A.W)) :=
  Algebra.adjoin A.W (Set.range fun k : ℕ =>
    Ring.inverse (k.factorial : Localization.Away (l : A.W)) * algebraMap A.W (Localization.Away (l : A.W)) A.xi ^ k)
def Acr (n : ℕ) : Type := A.Acr0 ⧸ Ideal.span {(l : A.Acr0) ^ n}
instance (n : ℕ) : CommRing (A.Acr n) := inferInstanceAs (CommRing (A.Acr0 ⧸ Ideal.span {(l : A.Acr0) ^ n}))
def toAcr (n : ℕ) : A.W →+* A.Acr n := (Ideal.Quotient.mk _).comp (algebraMap A.W A.Acr0)
variable {A} {B : PAlg l}
def mapW (f : A ⟶ B) : A.W →+* B.W := WittVector.map (Hom.f f)
theorem mapW_xi (f : A ⟶ B) : mapW f A.xi = B.xi := by
  have h : (mapW f).comp A.sW = B.sW := by
    ext x i
    simp only [mapW, sW, RingHom.comp_apply, WittVector.map_coeff]
    exact RingHom.congr_fun (Hom.comm f) _
  exact RingHom.congr_fun h _
def mapU (f : A ⟶ B) : A.U →+* B.U :=
  Ideal.quotientMap _ (mapW f) (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show mapW f A.xi ∈ Ideal.span {B.xi}
    rw [mapW_xi]; exact Ideal.mem_span_singleton_self _)
end PAlg
variable (l) in

def IsBase (A : PAlg l) : Prop := Function.Bijective A.s
variable (l) in

abbrev Test : Type 1 := ObjectProperty.FullSubcategory fun A : PAlg l => A.IsTest
end CrystallineSemistableComparison


