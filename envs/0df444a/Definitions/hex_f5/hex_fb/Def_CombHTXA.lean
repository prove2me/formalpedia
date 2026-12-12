-- Prove2me | Definitions.hex_f5.hex_fb.Def_CombHTXA
-- name    : CombHTXA
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T22:55:48.02237+00:00
-- url     : https://prove2.me/theorems/f5fbce9e-4bef-5654-8265-20295130c85c
-- title:
--   CombHT internal objects for build-trace-adaptive adversaries
-- statement:
--   (definitions, 6 defs (4 noncomputable), no lemmas). The objects the adaptive CombHT
--   statements mention: `QPA` (the per-adversary post-Build invariant `QP` of `Def_CombHT`, required for all
--   adversaries), `GpostA` (post-Build continuation with lookup strategy `ab` applied to the full build
--   trace), `QcRA`/`RAQA` (the common sub-measure `RAQ` of `Def_CombHT` with that continuation), `PsiRA` (the
--   Extract-coin map `PsiR` with strategy `ab (tpre ++ tr)`), `OrunI` (the run oracle `Orun` for a fixed input
--   instead of an adversary).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (CombHT), Section 9 (use inside the ORAM)

import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_89.hex_1b.Def_OblivHTXA
import Definitions.hex_9e.hex_cc.Def_CombHT

-- Rationale: the internal objects of the adaptive (build-trace-dependent lookup) CombHT proof that
-- its intermediate statements mention: the run oracle `OrunI` for a fixed input, the Extract-coin
-- map `PsiRA` and the common sub-measure `RAQA` with the lookup strategy applied to the build
-- trace, and their ingredients `QPA`, `GpostA`, `QcRA`.
set_option autoImplicit false
open OblivRAM OblivHT OblivHT2
section
set_option autoImplicit false
namespace CombXA.PostQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.ExtG CombX.PostJunk CombX.PostQ CombX.LkJunk
open OblivRAMLib2.SecX SmallX CombX.Junk2 CombX.ExtJunk CombX
variable {w : ℕ}
/-- `CombX.PostQ.QP` (the per-adversary Lookup/Extract-phase invariant after Build) required for
every adversary with input size `n`: the form needed when the lookup strategy depends on the build
trace. -/
def QPA {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
    {ctl0 : Regs w 990 → Op w 990} (p : LkP w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w) (e : EG w)
    (n m₁ m₂ : ℕ) (T fuel : ℕ) (y : Regs w 990 × Mem w × Trace) : Prop :=
  ∀ a : OblivHT.Adversary w n,
    QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e n m₁ m₂ a T fuel y
/-- The post-Build continuation (`postB`: lookups, then Extract) of a run whose pre-trace is `tpre`,
with the lookup strategy `ab (tpre ++ tb)` chosen from the full build trace. -/
noncomputable def GpostA {K n m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (tpre : Trace) :
    Option (Regs w K × Mem w × Trace) → PMF (Option (OutcomeX w n m₁ m₂))
  | none => PMF.pure none
  | some y => postB m₁ m₂ M fuel O (ab (tpre ++ y.2.2)) T y.1 y.2.1 (tpre ++ y.2.2)
end CombXA.PostQ
end
section
set_option autoImplicit false
namespace CombXA.HybSA
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.HybS CombXA.PostQ OblivHTXA CombX
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section outer
/-- The good-outcome predicate of the common sub-measure (`QPA` at the run oracle `OcD`). -/
def QcRA (o : OG w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (m₁ m₂ : ℕ)
    (T fuel : ℕ) (I : Fin o.e.g.q.n → Elem w) {K : ℕ} (hBK : K * o.e.g.q.B = 2 ^ w)
    (a : Lat o.e.g K) (O : Oracle w) (c : Fin o.e.g.q.n → Fin o.e.g.q.B ⊕ Fin o.e.g.q.n) :
    R3 w → Prop :=
  QPA (P := PO o) (Cm := cmOf o) (Sm := o.Sm) (ctl0 := ctlO o) o.p RepP RepB RepC
    (OcD o.e.g I hBK a O c) o.e o.e.g.q.n m₁ m₂ T fuel
/-- **The common sub-measure for build-trace-adaptive lookups**: `CombX.HybS.RAQ` with the
continuation `GpostA` (strategy `ab` applied to the build trace `trAll …`) and goodness `QcRA`. -/
noncomputable def RAQA (o : OG w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (m₁ m₂ : ℕ)
    (I : Fin o.e.g.q.n → Elem w)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T fuel : ℕ) {K : ℕ} (hBK : K * o.e.g.q.B = 2 ^ w)
    (τP bP τB bB jP sP jB s : ℕ) (a : Lat o.e.g K) (O : Oracle w)
    (z : Option (OutcomeX w o.e.g.q.n m₁ m₂)) : ℝ≥0∞ :=
  RA o.e.g τP bP τB bB jP sP jB s (fun a => βfun o.e.g a.1)
    (fun a => βfun_lt o.e.g a.1) I (fun a => a.2.1) (fun _ _ => s0B) (fun _ _ => c1 o.e.g)
    (fun _ _ => qR o.e.g.q.qA I) (vD o.e.g hBK) (QcRA o RepP RepB RepC m₁ m₂ T fuel I hBK)
    (fun a O c => GpostA (m₁ := m₁) (m₂ := m₂) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
      (OcD o.e.g I hBK a O c) ab T (trAll o.e.g.q (βfun o.e.g a.1))) a O z
end outer
end CombXA.HybSA
end
section
set_option autoImplicit false
namespace CombXA.C6Rw
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.SpecS CombX.C6Clip CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open scoped ENNReal
open OblivHTXA
variable {w : ℕ}
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
/-- The Extract-coin map `CombX.PsiR` with the lookup strategy `ab (tpre ++ tr)` chosen from the
build trace `tr`. -/
noncomputable def PsiRA (O' : Oracle w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    (tpre : Trace) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m)) :
    PsiT o.e.g L m (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :=
  fun tr => PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB)
    (LTC' := LTC') (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
    O' (ab (tpre ++ tr)) T tpre hpB hn ι tr
/-- The run oracle of `CombX.Orun` for a fixed input `I` (no adversary). -/
noncomputable def OrunI (I : Fin o.e.g.q.n → Elem w) {K : ℕ} [iB : NeZero o.e.g.q.B]
    [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w) (a : Lat o.e.g K) (O : Oracle w)
    (π : Equiv.Perm (Fin o.e.g.q.n)) : Oracle w :=
  OcD o.e.g I hBK a O (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)
end outer
end CombXA.C6Rw
end


