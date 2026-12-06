-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.generic.mem_genConf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:32:36.929379+00:00
-- url     : https://prove2.me/submissions/8e39b0e0-bc8c-4199-90ab-a562dc39855d

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_49.hex_4c.Thm_GlobalTheory_IntTerm_Term_M_eq
import Theorems.hex_ae.hex_04.Thm_GlobalTheory_IntTerm_isFrame_mul
import Theorems.hex_eb.hex_8d.Thm_GlobalTheory_IntTerm_pairM_mul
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
variable {t}
variable (t)
theorem solution {t : Term σ J T' g P} (h : t.generic) (hg : g ≠ 0) (hP : IsFrame σ J T P) :
    ∃ u ∈ UO E r, ((t.lat, P * u, t.fr) : Tri E n r) ∈ GenConf σ J T T' g (cT σ u * t.Zhat) := by
  obtain ⟨u, hu, k⟩ := t.adm.2
  refine ⟨u, hu, t.lat_mem.1, ⟨isFrame_mul hP hu.1, t.adm.1.1, ?_⟩, t.M_eq hg hu k ▸ h.2⟩
  simpa [Term.Zhat] using pairM_mul (σ := σ) (J := J) (P := P) (P' := t.fr) 1 u
