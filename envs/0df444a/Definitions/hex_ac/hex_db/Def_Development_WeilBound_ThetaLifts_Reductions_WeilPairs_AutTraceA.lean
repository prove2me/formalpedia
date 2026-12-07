-- Prove2me | Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:01.400516+00:00
-- url     : https://prove2.me/theorems/acdba0e6-788b-507d-998d-cbb89f0cd3fd
-- title:
--   Aut Trace A
-- statement:
--   Definitions and structural lemmas for Aut Trace A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutTraceA.lean

import Definitions.hex_c8.hex_6c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSer
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_70.Thm_PositivityTheory_ThKW_TauSpanIdentities_infRatF_injective
import Theorems.hex_0e.hex_68.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_ratWF
import Theorems.hex_38.hex_92.Thm_PositivityTheory_ThKW_infRatF_injective
import Theorems.hex_6f.hex_e1.Thm_PositivityTheory_ThKW_piWF_ratWF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
namespace PositivityTheory.ThKW.Trc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
theorem ratWF_injective (C : Ctx σ B JS JT ξ₀ θ ι) :
    Function.Injective (ratWF (F := F) : Matrix (Fin nT) (Fin nS) E → WOF F E nS nT) := fun x y h =>
  infRatF_injective B (by rw [← piWF_ratWF C, ← piWF_ratWF C, h])
def ratEquivF (C : Ctx σ B JS JT ξ₀ θ ι) : Matrix (Fin nT) (Fin nS) E ≃ ratLF F E nS nT :=
  Equiv.ofBijective (fun y => ⟨ratWF y, y, rfl⟩)
    ⟨fun _ _ h => ratWF_injective C (congrArg Subtype.val h), by rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩⟩
section Act
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
end Act
variable (σ JS JT ξ₀) in

def gaussQF (ψ : AddChar (AF F) ℂ) (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) (w : 𝓞 E)
    (a : Matrix (Fin nS) (Fin nS) E) (b : Matrix (Fin nT) (Fin nT) E) (y : Matrix (Fin nT) (Fin nS) E) : ℂ :=
  if b * y * a - y ∈ Λ then gamQF σ JS JT ξ₀ ψ (sgOF σ w • (b * y * a - y)) y else 0
section Left
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
end Left
def coefQF (σ : E →ₐ[F] E) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (ξ₀ : E) (B : Base F E)
    (s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ)
    (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) (w : 𝓞 E) (u : XFF F E nS nT)
    (y : Matrix (Fin nT) (Fin nS) E) : ℂ :=
  phaseF σ JS JT ξ₀ B.ψ w u * (B.ψ (symplOHF σ JS JT ξ₀ (ratWF y) u) *
    chiLatF σ JS JT ξ₀ B.ψ Λ w (ratWF y + (u : WOF F E nS nT)) *
    Complex.exp (-(Real.pi / 2 : ℂ) *
      (omV (HMF JS JT ξ₀ (tauB B)) (infRatF (tauB B) y) (jV s (infRatF (tauB B) y)) : ℝ)))
def sandF (b : Matrix (Fin nT) (Fin nT) E) (a : Matrix (Fin nS) (Fin nS) E) :
    Matrix (Fin nT) (Fin nS) E →+ Matrix (Fin nT) (Fin nS) E :=
  AddMonoidHom.mk' (fun x => b * x * a) (fun x y => by rw [Matrix.mul_add, Matrix.add_mul])
end PositivityTheory.ThKW.Trc
end


