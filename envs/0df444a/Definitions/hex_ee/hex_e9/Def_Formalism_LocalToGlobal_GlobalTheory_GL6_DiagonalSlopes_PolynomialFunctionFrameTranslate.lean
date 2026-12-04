-- Prove2me | Definitions.hex_ee.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:30:18.950349+00:00
-- url     : https://prove2.me/theorems/eee9f65a-740a-5afd-8e4d-965ea1ac6fc8
-- title:
--   Polynomial Function Frame Translate
-- statement:
--   Definitions and structural lemmas for Polynomial Function Frame Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PolynomialFunctionFrameTranslate.lean

import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_49.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_restriction_rational_form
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
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
section Gen
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {K : Type} [Field K]
def t2iSub (M : ι → Matrix (Fin n) (Fin n) K) :
    MvPolynomial (ι × Fin n × Fin n) K →ₐ[K] MvPolynomial (ι × Fin n × Fin n) K :=
  MvPolynomial.aeval fun x => ∑ a', MvPolynomial.C (M x.1 x.2.1 a') * MvPolynomial.X (x.1, a', x.2.2)
end Gen
section Transport
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Transport
section Reps
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def t2iM (γ : GL (Fin (D.R.N 0)) D.host.E) : D.what₂.Tau → Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.what₂.LL :=
  fun τ => (γ : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E).map
    (D.embE.comp (D.host.sigmaOf (D.eTau τ : D.R.GG) : D.host.E →+* D.host.E))
def t2iP (γ : GL (Fin (D.R.N 0)) D.host.E) (r : D.what₂.LL)
    (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N 0) × Fin (D.R.N 0)) D.what₂.LL) :
    MvPolynomial (D.what₂.Tau × Fin (D.R.N 0) × Fin (D.R.N 0)) D.what₂.LL :=
  MvPolynomial.C (r * ∏ τ, (t2iM γ τ).det ^ shiftOf (lamT u 0) τ) * t2iSub (t2iM γ) P
end Reps
section Norms
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def t2iT (s : D.what₂.LL →+* ℂ) (o : Frames (gramC (gramN D 0 (Nat.zero_le _)) (embS D s))) (c : (D.mem u).C.cls 0)
    (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N 0) × Fin (D.R.N 0)) D.what₂.LL) : ℝ :=
  ((D.mem u).C.wt 0 c).re * (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf (lamT u 0) τ)) *
    (nfAll ((D.fm u).lam 0) (subP o.1 (MvPolynomial.map s P)) (subP o.1 (MvPolynomial.map s P))).re
end Norms
section Iso
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def t2iRes (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) :
    ((D.fm u).lat 0).V :=
  (restriction_rational_form Tf hS x (fun c' => c' = c)).choose
def t2iDil (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) : (D.mem u).C.cls 0 ≃ (D.mem u).C.cls 0 where
  toFun := (D.fm u).dil 0 v a
  invFun := (D.fm u).dil 0 v a⁻¹
  left_inv c := by rw [← (D.fm u).dil_mul, inv_mul_cancel, (D.fm u).dil_one]
  right_inv c := by rw [← (D.fm u).dil_mul, mul_inv_cancel, (D.fm u).dil_one]
end Iso
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
end


