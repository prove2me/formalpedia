-- Prove2me | Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:37:07.581584+00:00
-- url     : https://prove2.me/theorems/2f1f1877-8c76-578f-ad71-b519c6816cc1
-- title:
--   Kernel At Point Penultimate Step First Coupled Kernel
-- statement:
--   Definitions and structural lemmas for Kernel At Point Penultimate Step First Coupled Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)
def idxEquiv {j : ℕ} (h : j < R.m) : L.β j ≃ Idx sel mu L j where
  toFun al := Idx.of al h
  invFun b := b.get h
  left_inv _ := rfl
  right_inv b := Idx.of_get b h h
variable (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable (sel mu cst L) in

structure Reps where
  rp : ∀ j b, MulAction.orbitRel.Quotient ((stepAt sel mu cst L Tp u j).G b) (GStep.D (stepAt sel mu cst L Tp u j) b) →
    (stepAt sel mu cst L Tp u j).D b
  spec : ∀ j b q, Quotient.mk (@MulAction.orbitRel _ _ _ ((stepAt sel mu cst L Tp u j).actD b)) (rp j b q) = q
variable {u Tp} (r : Reps sel mu cst L u Tp)
@[reducible] def Reps.step (j : ℕ) : GStep X.E X.K (R.N j) :=
  { stepAt sel mu cst L Tp u j with rp := r.rp j, rp_spec := r.spec j }
section Col
variable (rho : ∀ i, (r.step i).Cl → ℂ) (rho' : ∀ i, (r.step (i + 1)).Cl → ℂ)
  (jet : ∀ i, (r.step i).Cl → (r.step (i + 1)).Cl → (Pol ℂ X.Tau (R.N i) →ₗ[ℂ] Pol ℂ X.Tau (R.N (i + 1)))) (DG : ℕ)
@[reducible] def Reps.chain : ChainIn X.E X.K X.Tau R := ⟨r.step, rho, rho', jet, DG⟩
variable (hI : (r.chain rho rho' jet DG).Ok)
def kPt : PtKer (r.chain rho rho' jet DG) (W.hc u) := fun i b b' p p' => kAt W Ch sel mu cst L A u i b b' p p'
def colAt (φ : MfV W Ch u) (j : ℕ) (b : Idx sel mu L j) (p : PtAt R sel mu cst u j) : VV X.K (W.lamTrue u j) :=
  colPt hI (kPt W Ch A r rho rho' jet DG) (fun _ p => φ.1 p.1.1.deco) j b p
variable {b : L.β (m2 + 1)} {hY : YbHyp (R := R) sel mu cst L u m2 b} {P : LevFam X.E X.K R.r Pr.vGs}
  (hK : KerEquivC W Ch sel mu cst L A u m2 b hY P) (hF : ∀ j, (chF W sel mu L u j).Ok) (hL : L.Ok Ch sel mu cst G m2)
  (φ : MfV W Ch u)
def midForm : (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)).EqFun :=
  ∑ al, (cplKer1 ((chKerC W Ch sel mu cst L A u m2 b hY P hK).cp al)).op (hF m2 al)
    ((chKerC W Ch sel mu cst L A u m2 b hY P hK).kk.colTo hF m2 (startC hL u φ) al)
end Col
end GlobalTheory.Mem.Col2.KerRat


