-- Prove2me | Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:55:15.994633+00:00
-- url     : https://prove2.me/theorems/280b329f-9344-5909-80e5-a4050c355133
-- title:
--   Pderiv Comm
-- statement:
--   Definitions and structural lemmas for Pderiv Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
section Abstract
variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq σ]
def wOp (e : κ → σ) (p : κ → Prop) [DecidablePred p] (k : κ) (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  if p k then X (e k) * Q else -pderiv (e k) Q
def vOp (e : κ → σ) (p : κ → Prop) [DecidablePred p] (k : κ) (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  if p k then pderiv (e k) Q else X (e k) * Q
def fc (p : κ → Prop) [DecidablePred p] (k : κ) (c : ℂ) : ℂ := if p k then c else conj c
def mA (p : κ → Prop) [DecidablePred p] (A : Matrix κ κ ℂ) (k l : κ) : ℂ :=
  if (p k ↔ p l) then fc p k (A k l) else 0
def nA (p : κ → Prop) [DecidablePred p] (A : Matrix κ κ ℂ) (k l : κ) : ℂ :=
  if (p k ↔ p l) then 0 else fc p k (A k l)
def gT (e : κ → σ) (p : κ → Prop) [DecidablePred p] (A : Matrix κ κ ℂ) (P : MvPolynomial σ ℂ) (k l : κ) :
    MvPolynomial σ ℂ :=
  C (mA p A k l) * X (e k) * pderiv (e l) P + C (nA p A k l / 2) * X (e k) * X (e l) * P -
    C (conj (nA p A k l) / 2) * pderiv (e k) (pderiv (e l) P)
end Abstract
section Concrete
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
def sgB {k : ℕ} (p : ℕ) (a : Fin k) : Bool := decide ((a : ℕ) < p)
variable {m n : ℕ}
def aK (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun k l => (Y * Matrix.single l.1 l.2 (1 : ℂ) - Matrix.single l.1 l.2 (1 : ℂ) * X) k.1 k.2
def pp (pS pT : ℕ) (k : Fin m × Fin n) : Prop := PosF (m := m) (n := n) pS pT k.1 k.2
instance (pS pT : ℕ) : DecidablePred (pp (m := m) (n := n) pS pT) :=
  fun k => inferInstanceAs (Decidable (PosF pS pT k.1 k.2))
def sL (pS pT : ℕ) (k : Fin m × Fin n) : ℂ := sgn (sgB pT k.1) * sgn (sgB pS k.2)
section Coef
variable {sS BS XS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT : Matrix (Fin m) (Fin m) ℂ} {pS pT : ℕ}
end Coef
section Final
variable {D : D7} (τ : D.what₂.Tau) {sS BS XS GS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT GT : Matrix (Fin m) (Fin m) ℂ}
  (pS pT : ℕ)
def eV (k : Fin m × Fin n) : FVar D m n := (τ, k.1, k.2)
def tT (P : MvPolynomial (FVar D m n) ℂ) (k l : Fin m × Fin n) : MvPolynomial (FVar D m n) ℂ :=
  wOp (eV τ) (pp pS pT) k (vOp (eV τ) (pp pS pT) l P)
end Final
end Concrete
end GlobalTheory.WeilReal.QuadAlg


