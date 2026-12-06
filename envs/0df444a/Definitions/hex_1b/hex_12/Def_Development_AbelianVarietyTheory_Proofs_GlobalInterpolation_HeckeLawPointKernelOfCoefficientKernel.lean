-- Prove2me | Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:52:19.419298+00:00
-- url     : https://prove2.me/theorems/1b129a76-9b22-5eb2-9279-82d84ac30d0f
-- title:
--   Hecke Law Point Kernel Of Coefficient Kernel
-- statement:
--   Definitions and structural lemmas for Hecke Law Point Kernel Of Coefficient Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HeckeLawPointKernelOfCoefficientKernel.lean

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
section Corr
variable {q : ℕ} {F : Type} [Field F] {Lc Lc' : LocF q F} {n : ℕ} (e : Lc'.K ≃+* Lc.K)
def Corr (p : LocF.PP Lc n) (r : LocF.PP Lc' n) : Prop :=
  ∀ x : Fin n → Lc'.K, ((fun a => e (x a)) ∈ p.1.L ↔ x ∈ r.1.L) ∧ p.1.f (fun a => e (x a)) = r.1.f x
variable {e}
end Corr
section Step
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}
theorem tAt (sp : Split A T) : TAt T ST :=
  ⟨fun P => ⟨sp.T_mem P.1 P.2, sp.T_nsq P.1 P.2⟩, fun P Q => sp.nonconj P.1 P.2 Q.1 Q.2⟩
end Step
section Real
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
end Real
end GlobalTheory.LvT.Built.UK


