-- Prove2me | Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:01:49.658917+00:00
-- url     : https://prove2.me/theorems/07c027c0-073e-59b6-9d0f-aef397860b48
-- title:
--   Lv Same Zero
-- statement:
--   Definitions and structural lemmas for Lv Same Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_corresponding_representatives_same_deco

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
section Deco
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
def redEq {N N' : Submodule (𝓞 X.E) (Fin n → X.E)} (h : N = N') (P : HeightOneSpectrum (𝓞 X.E)) : TDat.Red N P ≃+ TDat.Red N' P :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq N N' h) (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])).toAddEquiv
def redN {d' d : DecoSet X.E n ST SG} (h : d' = d) (P : ST) : TDat.Red d'.1.N P.1 ≃+ TDat.Red d.1.N P.1 :=
  redEq (congrArg (fun e : DecoSet X.E n ST SG => e.1.N) h) P.1
def redK {d' d : DecoSet X.E n ST SG} (h : d' = d) (P : ST) :
    TDat.Red (d'.1.dnN P) P.1 ≃+ TDat.Red (d.1.dnN P) P.1 :=
  redEq (congrArg (fun e : DecoSet X.E n ST SG => e.1.dnN P) h) P.1
open Classical in

def fvD (d : DecoSet X.E n ST SG) (P : ST) : Module.Dual (Res P.1) (TDat.Red d.1.N P.1) :=
  if h : ∃ φ : Module.Dual (Res P.1) (TDat.Red d.1.N P.1), ∀ x : d.1.N, φ (Submodule.Quotient.mk x) = d.1.f P x then h.choose else 0
open Classical in

def teD (d : DecoSet X.E n ST SG) (T : ℕ) (P : ST) : TDat.Red (d.1.dnN P) P.1 :=
  if h : ∃ t : d.1.dnN P, ∃ e ∈ d.1.N, d.1.f P e = 1 ∧ (t : Fin n → X.E) = (T : 𝓞 X.E) • e
  then Submodule.Quotient.mk h.choose else 0
end Deco
section Pts2
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n}
end Pts2
attribute [local instance] starE
section Top
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
end Top
section Lv
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
end Lv
section Fields
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
include hOk in
theorem rep_eCls0 (c : (I.stp u I.mu0 0).Cl) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from (I.stp u a 0).rep (I.eCls0 l u a c)).1.1.deco =
      (show PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u 0 from (I.stp u I.mu0 0).rep c).1.1.deco :=
  ClsZero.stepZero_corresponding_representatives_same_deco hOk u a _ c
def eLvA (v : (I.atIn u a).ST) (c : (I.stp u I.mu0 0).Cl) : ((I.atIn u a).A 0).lv v (I.eCls0 l u a c) ≃+ ((I.atIn u I.mu0).A 0).lv v c :=
  redN (rep_eCls0 I hOk l u a c) v
def eLkA (v : (I.atIn u a).ST) (c : (I.stp u I.mu0 0).Cl) : ((I.atIn u a).A 0).lk v (I.eCls0 l u a c) ≃+ ((I.atIn u I.mu0).A 0).lk v c :=
  redK (rep_eCls0 I hOk l u a c) v
end Fields
section Cls
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
end Cls
section Bw
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
end Bw
end GlobalTheory.Mem.Col2.TC.StepZero
end


