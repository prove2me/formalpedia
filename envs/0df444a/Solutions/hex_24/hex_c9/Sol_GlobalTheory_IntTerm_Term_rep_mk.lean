-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.rep_mk
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:59:52.453148+00:00
-- url     : https://prove2.me/submissions/076dbe04-c96f-42a3-8de3-5dac40ec33c4

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_IntTerm_Move_transp
import Theorems.hex_82.hex_f2.Thm_GlobalTheory_IntTerm_Term_mk_eq_mk
import Theorems.hex_d8.hex_72.Thm_GlobalTheory_IntTerm_Term_mk_fr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
end Term
end Basic
end GlobalTheory.IntTerm
end
end
section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
theorem move_fr_mk (hJ : IsUnit J.det) (c : Col σ J P) (hA : admitted σ J T' g c.lat P A) :
    Move σ J c.lat P (mk c A hA).fr A :=
  (mk_eq_mk hJ c (mk c A hA).adm hA).1 (mk c A hA).mk_fr
end Term
end Basic
end GlobalTheory.IntTerm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
theorem solution (hJ : IsUnit J.det) (hP : IsFrame σ J T P) (c : Col σ J P) (hA : admitted σ J T' g c.lat P A) :
    (mk c A hA).Rep c.lat A := by
  exact (move_fr_mk hJ c hA).transp hP
