-- Prove2me | Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:28.467997+00:00
-- url     : https://prove2.me/theorems/ebd3ebe1-380e-5388-99e2-173a4204c817
-- title:
--   Poly Sub Comm
-- statement:
--   Definitions and structural lemmas for Poly Sub Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolySubComm.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LKRes
open scoped TensorProduct
namespace GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K)
def polySub : Subalgebra ℚ_[p] (Matrix (Fin n) (Fin n) K) := (Algebra.adjoin K {γ}).restrictScalars ℚ_[p]
theorem mem_polySub {x : Matrix (Fin n) (Fin n) K} : x ∈ polySub p K n γ ↔ x ∈ Algebra.adjoin K {γ} :=
  Iff.rfl
theorem polySub_comm (a b : polySub p K n γ) : a * b = b * a :=
  Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (mem_polySub p K n γ |>.1 b.2)
    (fun y hy => by
      rw [Set.mem_singleton_iff.1 hy]
      exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (mem_polySub p K n γ |>.1 a.2)
        (Commute.refl γ)).symm)).eq
def PolyAlg : Type := polySub p K n γ
instance : CommRing (PolyAlg p K n γ) :=
  { (polySub p K n γ).toRing with mul_comm := polySub_comm p K n γ }
instance : Algebra ℚ_[p] (PolyAlg p K n γ) := inferInstanceAs (Algebra ℚ_[p] (polySub p K n γ))
instance [FiniteDimensional ℚ_[p] K] : Module.Finite ℚ_[p] (PolyAlg p K n γ) :=
  inferInstanceAs (Module.Finite ℚ_[p] (polySub p K n γ))
def val : PolyAlg p K n γ →ₐ[ℚ_[p]] Matrix (Fin n) (Fin n) K := (polySub p K n γ).val
variable (r : ℕ)
def phi : PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r →ₐ[ℚ_[p]] Matrix (Fin n) (Fin n) (KQ p K r) :=
  Algebra.TensorProduct.lift (((inclK p K r).mapMatrix).comp (val p K n γ))
    (((Algebra.ofId (KQ p K r) (Matrix (Fin n) (Fin n) (KQ p K r))).restrictScalars ℚ_[p]).comp (inclQ p K r))
    (fun x y => (Algebra.commutes (inclQ p K r y) (((inclK p K r).mapMatrix.comp (val p K n γ)) x)).symm)
def tw : PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r →ₐ[ℚ_[p]] PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r :=
  Algebra.TensorProduct.map (AlgHom.id ℚ_[p] _) (frobQ p r)
end GlobalTheory.PolyTensor


