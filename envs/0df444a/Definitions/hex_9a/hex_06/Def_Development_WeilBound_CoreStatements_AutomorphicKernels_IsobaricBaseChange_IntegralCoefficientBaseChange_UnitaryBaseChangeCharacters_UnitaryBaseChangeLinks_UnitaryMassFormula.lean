-- Prove2me | Definitions.hex_9a.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormula
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormula
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:03:11.638026+00:00
-- url     : https://prove2.me/theorems/9a0640ac-80d9-5ad8-9c7e-89be5a3bd8a8
-- title:
--   Unitary Mass Formula
-- statement:
--   Definitions and structural lemmas for Unitary Mass Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryMassFormula.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_57.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_TwistedGLMassFormulaStatement
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_dc.hex_d0.Thm_GlobalTheory_DefU_ClassFin_cT_pFin
import Theorems.hex_69.hex_00.Thm_GlobalTheory_DefU_ClassFin_continuous_finGL
import Theorems.hex_8a.hex_0e.Thm_GlobalTheory_DefU_ClassFin_finGL_pFin
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.MassU
section Ring
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
def tau (n : ℕ) (c : R →+* R) : GL (Fin n) R →* GL (Fin n) R := (invT n R).comp (GeneralLinearGroup.map c)
theorem tau_inv_val (c : R →+* R) (g : GL (Fin n) R) : ((tau n c g)⁻¹).val = cT c g.val := rfl
theorem tau_eq_iff (c : R →+* R) (g : GL (Fin n) R) : tau n c g = g ↔ cT c g.val * g.val = 1 := by
  rw [← tau_inv_val, ← Units.val_mul, Units.val_eq_one, inv_mul_eq_one]
end Ring
section Adelic
open GlobalTheory.DefU.ClassFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def pU : finU E n →* GL (Fin n) (Af E) :=
  ((GeneralLinearGroup.map (pFin E)).comp (UA E n).subtype).comp (finU E n).subtype
theorem finGL_pU (k : finU E n) : finGL E n (pU k) = k.1.1 := finGL_pFin k
theorem pU_injective : Function.Injective (pU (E := E) (n := n)) := fun a b h =>
  Subtype.ext (Subtype.ext (by rw [← finGL_pU, h, finGL_pU]))
theorem continuous_pU : Continuous (pU (E := E) (n := n)) :=
  (Continuous.units_map _ (continuous_id.matrix_map (continuous_snd : Continuous (pFin E)))).comp
    (continuous_subtype_val.comp continuous_subtype_val)
theorem tau_pU (k : finU E n) : tau n (conjFin (cc E)) (pU k) = pU k := (tau_eq_iff _ _).2 (cT_pFin k.1)
def sU (g : GL (Fin n) (Af E)) (h : tau n (conjFin (cc E)) g = g) : finU E n :=
  ⟨⟨finGL E n g, finGL_mem_UA _ ((tau_eq_iff _ _).1 h)⟩, pInf_finGL _⟩
theorem pU_sU (g : GL (Fin n) (Af E)) (h : tau n (conjFin (cc E)) g = g) : pU (sU g h) = g := pFin_finGL g
def centEquiv (x : finU E n) (δ : GL (Fin n) (Af E))
    (h : ∀ g, g ∈ twCent (thF E n) δ ↔ tau n (conjFin (cc E)) g = g ∧ g * pU x = pU x * g) :
    twCent (MonoidHom.id (finU E n)) x ≃ₜ* twCent (thF E n) δ where
  toFun t := ⟨pU t.1, (h _).2 ⟨tau_pU _, by
    have ht : t.1 * x = x * t.1 := t.2
    rw [← map_mul, ht, map_mul]⟩⟩
  invFun g := ⟨sU g.1 ((h _).1 g.2).1, pU_injective (by
    rw [MonoidHom.id_apply, map_mul, map_mul, pU_sU]
    exact ((h _).1 g.2).2)⟩
  left_inv t := Subtype.ext (pU_injective (pU_sU _ (tau_pU t.1)))
  right_inv g := Subtype.ext (pU_sU _ ((h _).1 g.2).1)
  map_mul' a b := Subtype.ext (map_mul pU a.1 b.1)
  continuous_toFun := Continuous.subtype_mk (continuous_pU.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_finGL.comp continuous_subtype_val) _) _) _
end Adelic
end GlobalTheory.BCT.MassU


