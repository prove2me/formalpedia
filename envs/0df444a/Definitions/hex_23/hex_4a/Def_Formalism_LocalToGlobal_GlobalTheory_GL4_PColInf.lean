-- Prove2me | Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:59:59.197149+00:00
-- url     : https://prove2.me/theorems/234a4213-61bb-5c9d-98b3-3025793613bc
-- title:
--   PCol Inf
-- statement:
--   Definitions and structural lemmas for PCol Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColInf.lean

import Mathlib
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.REAL (fockF)
section NF
variable {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
def gramZ (Z : ZBasis lam) : Matrix Z.J0 Z.J0 ℝ :=
  Matrix.of fun k k' => (nfAll lam (MvPolynomial.map (Int.castRingHom ℂ) (Z.bZ k')) (MvPolynomial.map (Int.castRingHom ℂ) (Z.bZ k))).re
end NF
section Rec
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
def invFr (v : InfinitePlace D.what₂.LL) (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) : GL (Fin (D.R.N 0)) ℂ :=
  brpGL ℂ (Matrix.reindex (CV.eQ c τ) (CV.eQ c τ) ((CV.Q c τ).X v)⁻¹) (by
    rw [Matrix.det_reindex_self, Matrix.det_nonsing_inv]
    exact ((CV.Q_good c τ).1 v).ringInverse)
def tcAt (v : InfinitePlace D.what₂.LL) (c : (D.mem u).C.cls 0) (x : ((D.fm u).lat 0).V) : Pol ℂ D.what₂.Tau (D.R.N 0) :=
  actP ((D.fm u).lam 0) (invFr CV v c) (MvPolynomial.map v.embedding (CV.co x c))
end Rec
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


