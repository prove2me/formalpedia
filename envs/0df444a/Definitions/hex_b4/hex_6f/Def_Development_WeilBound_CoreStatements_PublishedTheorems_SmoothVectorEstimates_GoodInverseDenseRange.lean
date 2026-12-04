-- Prove2me | Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:18:31.748759+00:00
-- url     : https://prove2.me/theorems/b46f8b00-5d17-5327-a4c1-9d44cf343fec
-- title:
--   Good Inverse Dense Range
-- statement:
--   Definitions and structural lemmas for Good Inverse Dense Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
def GoodInv (B : Type) [CommRing B] [TopologicalSpace B] : Prop :=
  IsOpen {x : B | IsUnit x} ∧ ∀ x : B, IsUnit x → ContinuousAt Ring.inverse x
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
abbrev BS (S : Finset (Pl E)) : Type := ((v : S) → v.1.adicCompletion E) × Cinf E
def jS (S : Finset (Pl E)) : E →+* BS S :=
  RingHom.prod (RingHom.pi fun v : S => algebraMap E (v.1.adicCompletion E)) ((pInf E).comp (algebraMap E (Ad E)))
def ρS (S : Finset (Pl E)) : Ad E →+* BS S :=
  RingHom.prod (RingHom.pi fun v : S => (pLoc E v.1).comp (pFin E)) (pInf E)
open Classical in

def fSr (S : Finset (Pl E)) (p : (v : S) → v.1.adicCompletion E) : (w : Pl E) → w.adicCompletion E :=
  fun w => if h : w ∈ S then p ⟨w, h⟩ else 0
omit [IsTotallyComplex E] in
theorem fSr_of_mem (S : Finset (Pl E)) (p : (v : S) → v.1.adicCompletion E) {w : Pl E} (h : w ∈ S) :
    fSr S p w = p ⟨w, h⟩ := by
  classical
  unfold fSr; rw [dif_pos h]
omit [IsTotallyComplex E] in
theorem fSr_of_not_mem (S : Finset (Pl E)) (p : (v : S) → v.1.adicCompletion E) {w : Pl E} (h : w ∉ S) :
    fSr S p w = 0 := by
  classical
  unfold fSr; rw [dif_neg h]
omit [IsTotallyComplex E] in
theorem fSr_mul (S : Finset (Pl E)) (p q : (v : S) → v.1.adicCompletion E) : fSr S (p * q) = fSr S p * fSr S q := by
  funext w
  by_cases h : w ∈ S
  · rw [Pi.mul_apply, fSr_of_mem S _ h, fSr_of_mem S _ h, fSr_of_mem S _ h]; rfl
  · rw [Pi.mul_apply, fSr_of_not_mem S _ h, fSr_of_not_mem S _ h, fSr_of_not_mem S _ h, zero_mul]
omit [IsTotallyComplex E] in
theorem fSr_add (S : Finset (Pl E)) (p q : (v : S) → v.1.adicCompletion E) : fSr S (p + q) = fSr S p + fSr S q := by
  funext w
  by_cases h : w ∈ S
  · rw [Pi.add_apply, fSr_of_mem S _ h, fSr_of_mem S _ h, fSr_of_mem S _ h]; rfl
  · rw [Pi.add_apply, fSr_of_not_mem S _ h, fSr_of_not_mem S _ h, fSr_of_not_mem S _ h, zero_add]
omit [IsTotallyComplex E] in
theorem fSr_zero (S : Finset (Pl E)) : fSr S 0 = 0 := by
  funext w
  by_cases h : w ∈ S
  · rw [fSr_of_mem S _ h]; rfl
  · rw [fSr_of_not_mem S _ h]; rfl
omit [IsTotallyComplex E] in
theorem fSr_int (S : Finset (Pl E)) (p : (v : S) → v.1.adicCompletion E) :
    ∀ v ∈ (↑S : Set (Pl E))ᶜ, fSr S p v ∈ (v.adicCompletionIntegers E : Set (v.adicCompletion E)) := by
  intro v hv
  rw [fSr_of_not_mem S p hv]
  exact zero_mem _
def fS (S : Finset (Pl E)) : ((v : S) → v.1.adicCompletion E) →ₙ+* Af E where
  toFun p := ⟨fSr S p, Filter.mem_of_superset S.finite_toSet.compl_mem_cofinite (fSr_int S p)⟩
  map_mul' p q := Subtype.ext (fSr_mul S p q)
  map_zero' := Subtype.ext (fSr_zero S)
  map_add' p q := Subtype.ext (fSr_add S p q)
def σS (S : Finset (Pl E)) : BS S →ₙ+* Ad E where
  toFun b := ((infEq E b.2, fS S b.1) : InfiniteAdeleRing E × Af E)
  map_mul' _ _ := Prod.ext (map_mul (infEq E) _ _) (map_mul (fS S) _ _)
  map_zero' := Prod.ext (map_zero (infEq E)) (map_zero (fS S))
  map_add' _ _ := Prod.ext (map_add (infEq E) _ _) (map_add (fS S) _ _)
end PositivityTheory.jumpWindows.GoodInverseDenseRange
namespace PositivityTheory.jumpWindows
end PositivityTheory.jumpWindows
end


