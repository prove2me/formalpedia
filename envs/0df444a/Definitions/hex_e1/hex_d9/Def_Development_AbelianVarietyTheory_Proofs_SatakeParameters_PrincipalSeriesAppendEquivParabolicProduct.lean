-- Prove2me | Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:02:51.576011+00:00
-- url     : https://prove2.me/theorems/e1d9b587-233d-5bc5-9e06-545fb0538eba
-- title:
--   Principal Series Append Equiv Parabolic Product
-- statement:
--   Definitions and structural lemmas for Principal Series Append Equiv Parabolic Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_SmGL_Stages_pr_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Topology Filter
open scoped TensorProduct
namespace GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
abbrev eSt (r t : ℕ) : Fin r ⊕ Fin t ≃ Fin (r + t) := stdSum (rfl : r + t = r + t)
abbrev sB {n : ℕ} (χ : Fin n → kˣ →* ℂˣ) : Representation ℂ (parab k (points (Fin n))) ℂ :=
  (twist ((ofChar (torusChar χ)).comp (leviTorus k (Fin n)).symm.toMonoidHom)
    (deltaHalf k (fun _ : Fin n => Unit))).comp (leviProj k (points (Fin n)))
def dg {n : ℕ} : parab k (points (Fin n)) →* (Fin n → kˣ) :=
  (leviTorus k (Fin n)).symm.toMonoidHom.comp (leviProj k (points (Fin n)))
variable (k) in

def twoBlockParabolicFirstBlock (r t : ℕ) : parab k (two (eSt r t)) →* GL (Fin r) k := (MonoidHom.fst _ _).comp (Stages.pr _)
variable (k) in

def midPar (r t : ℕ) : Subgroup (GL (Fin (r + t)) k) :=
  ((parab k (points (Fin r))).comap (twoBlockParabolicFirstBlock k r t)).map (parab k (two (eSt r t))).subtype
theorem midPar_le (r t : ℕ) : midPar k r t ≤ parab k (two (eSt r t)) := Subgroup.map_subtype_le _
theorem mem_midPar (r t : ℕ) (q : parab k (two (eSt r t))) :
    (q : GL (Fin (r + t)) k) ∈ midPar k r t ↔ twoBlockParabolicFirstBlock k r t q ∈ parab k (points (Fin r)) := by
  constructor
  · rintro ⟨x, hx, hxq⟩
    obtain rfl : x = q := Subtype.ext hxq
    exact hx
  · intro h
    exact ⟨q, h, rfl⟩
end GlobalTheory.SmGL.PrinProd
namespace GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
def incl : midPar k r t →* parab k (two (eSt r t)) := Subgroup.inclusion (midPar_le r t)
def fstB : midPar k r t →* parab k (points (Fin r)) :=
  ((twoBlockParabolicFirstBlock k r t).comp incl).codRestrict _ fun q => (mem_midPar r t (incl q)).1 q.2
def rho1 (ψ₁ : Fin r → kˣ →* ℂˣ) (ψ₂ : Fin t → kˣ →* ℂˣ) :=
  Representation.tprod ((sB ψ₁).comp fstB) ((Stages.tauSnd (eSt r t) (prinSeries ψ₂)).comp incl)
end GlobalTheory.SmGL.PrinProd
namespace GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
def cB {n : ℕ} (χ : Fin n → kˣ →* ℂˣ) (p : parab k (points (Fin n))) : ℂˣ :=
  deltaHalf k (fun _ : Fin n => Unit) (leviProj k (points (Fin n)) p) * torusChar χ (dg p)
end GlobalTheory.SmGL.PrinProd
namespace GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
def sndB : midPar k r t →* GL (Fin t) k := (MonoidHom.snd _ _).comp ((Stages.pr (eSt r t)).comp incl)
theorem sec_mem (m : GL (Fin t) k) :
    ((Stages.sec (eSt r t) (1, m) : parab k (two (eSt r t))) : GL (Fin (r + t)) k) ∈ midPar k r t :=
  (mem_midPar r t _).2 (by
    show (Stages.pr (eSt r t) (Stages.sec (eSt r t) (1, m))).1 ∈ _
    rw [Stages.pr_sec]; exact one_mem _)
def secS : GL (Fin t) k →* midPar k r t :=
  ((parab k (two (eSt r t))).subtype.comp ((Stages.sec (eSt r t)).comp (MonoidHom.inr _ _))).codRestrict _
    sec_mem
def tau2 (ψ₁ : Fin r → kˣ →* ℂˣ) : Representation ℂ (midPar k r t) ℂ :=
  twist ((sB ψ₁).comp fstB) ((Stages.dl (eSt r t)).comp incl)
end GlobalTheory.SmGL.PrinProd
namespace GlobalTheory.SmGL.PrinProd
end GlobalTheory.SmGL.PrinProd


