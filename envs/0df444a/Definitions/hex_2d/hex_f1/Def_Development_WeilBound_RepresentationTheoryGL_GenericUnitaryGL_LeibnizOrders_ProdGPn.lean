-- Prove2me | Definitions.hex_2d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_ProdGPn
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_ProdGPn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:42:39.56813+00:00
-- url     : https://prove2.me/theorems/2df1c00b-93df-58c4-b244-f7e5821d6e3e
-- title:
--   Prod GPn
-- statement:
--   Definitions and structural lemmas for Prod GPn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/LeibnizOrders/ProdGPn.lean

import Mathlib
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open scoped TensorProduct
namespace GlobalTheory.RgGu.Leib
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def dpowM (n : ℕ) (s : ℝ) : Mir k n →* ℂˣ := (dpow (n + 1) s).comp (Mir k n).subtype
def mtw {n : ℕ} (τ : MRep k n) (s : ℝ) : MRep k n := ⟨τ.V, twist τ.ρ (dpowM n s)⟩
def mcast {a b : ℕ} (h : a = b) (τ : MRep k a) : MRep k b := h ▸ τ
def gres {n : ℕ} (π : GRep k (n + 1)) : MRep k n := resM k π.ρ
def phiN (ψ : AddChar k Circle) {n : ℕ} (τ : MRep k (n + 1)) : MRep k n := mtw (MRep.phiM k ψ τ) (-1 / 2)
def psiN {n : ℕ} (τ : MRep k n) : GRep k n := (⟨_, psiMinus k τ.ρ⟩ : GRep k n).tw (-1 / 2)
def prodGPn {m j : ℕ} (ρ : GRep k m) (τ : MRep k j) : MRep k (m + j) :=
  ⟨_, prodGP (ρ.tw (((j + 1 : ℕ) : ℝ) / 2)).ρ (mtw τ (-((m : ℕ) : ℝ) / 2)).ρ⟩
def prodPGn {i t : ℕ} (τ : MRep k i) (σ : GRep k t) : MRep k (i + t) :=
  ⟨_, prodPG (mtw τ (((t : ℕ) : ℝ) / 2)).ρ (σ.tw (-((i + 1 : ℕ) : ℝ) / 2)).ρ⟩
def MIso {n : ℕ} (A B : MRep k n) : Prop := Nonempty (A.ρ.Equiv B.ρ)
def GIso {n : ℕ} (A B : GRep k n) : Prop := Nonempty (A.ρ.Equiv B.ρ)
def MExt {n : ℕ} (A B C : MRep k n) : Prop :=
  ∃ S : Subrepresentation B.ρ, Nonempty ((subQuot S ⊥).Equiv A.ρ) ∧ Nonempty ((subQuot ⊤ S).Equiv C.ρ)
end GlobalTheory.RgGu.Leib
end


