-- Prove2me | Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:35:24.850848+00:00
-- url     : https://prove2.me/theorems/53b3821e-7cb4-4503-bd1a-d0c0fb33d73d
-- title:
--   Support Proposition
-- statement:
--   Definitions and structural lemmas for Support Proposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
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
namespace Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section AbsSums
variable {P : Type*} {C : P → Type*}
def OffS (θ0 : ∀ p, C p) (S : Finset P) : Type _ := {θ : ∀ p, C p // ∀ p ∉ S, θ p = θ0 p}
end AbsSums
section Top
variable {D : Formalism.BasicNotions.D7}
def autP (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (o : Option ((M p).Cls D.R.rS)) : ℂ :=
  match o with
  | some c => (((M p).nAut c : ℕ) : ℂ)
  | none => 1
def autPR (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (o : Option ((M p).Cls D.R.rS)) : ℝ :=
  match o with
  | some c => (((M p).nAut c : ℕ) : ℝ)
  | none => 1
def autR (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (th : ∀ p, Option ((M p).Cls D.R.rS)) : ℝ :=
  ∏ᶠ p, autPR M p (th p)
def locF (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D)
    (w w' : Point D.host.E (D.R.rS + 1)) (o : Option ((M p).Cls D.R.rS)) : ℂ :=
  BBtop M δ T T' p w o * starRingEnd ℂ (BBtop M δ T T' p w' o) / autP M p o
def BBsq (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D)
    (w : Point D.host.E (D.R.rS + 1)) : Prop :=
  Summable fun o : Option ((M p).Cls D.R.rS) => ‖BBtop M δ T T' p w o‖ ^ 2 / ‖autP M p o‖
def UnramOff (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ)
    (θ0 : ∀ p, Option ((M p).Cls D.R.rS)) (S : Finset (PlF D)) (w : Point D.host.E (D.R.rS + 1)) : Prop :=
  ∀ p ∉ S, autP M p (θ0 p) = 1 ∧ ∀ o, BBtop M δ T T' p w o = if o = θ0 p then 1 else 0
def Restricted {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (θ0 θ : ∀ p, Option ((M p).Cls D.R.rS)) :
    Prop :=
  {p | θ p ≠ θ0 p}.Finite
variable {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p, (D.s.atP p).Fp} {T T' : ℕ}
end Top
section Pos
variable {D : Formalism.BasicNotions.D7}
end Pos
section Vec
section LocCls
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end LocCls
variable {D : Formalism.BasicNotions.D7}
end Vec
section PropSix
variable {D : Formalism.BasicNotions.D7}
def TopLocal {Y : TermTie D} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {u u' : D.what₂.Word} (X : TermLoc D Y δ M u u') : Prop :=
  ∃ θ0 : ∀ p, Option ((M p).Cls D.R.rS),
    (∀ w : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0 →
      (∃ S : Finset (PlF D), UnramOff M δ (D.mem u).A.T (D.mem u').A.T θ0 S w) ∧
        ∀ p, BBsq M δ (D.mem u).A.T (D.mem u').A.T p w) ∧
    ∀ γ : D.s.Term u u', D.s.generic γ → Gpt (D.mem u).A.T (D.mem u').A.T (D.s.ptOf γ) ≠ 0 →
      Restricted θ0 (thCls X γ)
end PropSix
end Formalism.L2.SG.Pf


