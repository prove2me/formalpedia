-- Prove2me | Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:01:36.396154+00:00
-- url     : https://prove2.me/theorems/dd20ce62-a1d2-5778-bdb9-4ff5f90ba008
-- title:
--   MLat Any Level Of Full Lattice
-- statement:
--   Definitions and structural lemmas for MLat Any Level Of Full Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Theorems.hex_03.hex_64.Thm_Formalism_BasicNotions_DV_aMinusQ_int
import Theorems.hex_13.hex_65.Thm_Formalism_BasicNotions_DV_aPlusQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
abbrev kapRows (D : D7) : Rows.Data D.R :=
  { D.what₂ with
    kaBig := fun j τ i => (DV.aPlusQ_int D j τ i).choose
    kaSmall := fun j τ c => -(DV.aMinusQ_int D j τ c).choose }
set_option maxHeartbeats 4000000 in

def kapRec (D : D7) : D7 :=
  { D with
    what₂ := kapRows D
    nd := { D.nd with }
    ntw := { D.ntw with }
    naut := { D.naut with }
    nbc := { D.nbc with }
    nexp := { D.nexp with }
    ntypes := { D.ntypes with }
    nth := { D.nth with } }
theorem kapDef_kapRec (D : D7) : DV.KapDef (kapRec D) := fun j _ _ τ =>
  ⟨fun i => (DV.aPlusQ_int D j τ i).choose_spec.symm, fun c => by
    show ((-(DV.aMinusQ_int D j τ c).choose : ℤ) : ℚ) = -DV.aMinusQ D j τ c
    rw [Int.cast_neg, ← (DV.aMinusQ_int D j τ c).choose_spec]⟩
def kapCore {D : D7} (T : Core D) : Core (kapRec D) :=
  { T with Q := { T.Q with } }
section Readings
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type} (V : TH.HSp D)
  {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
  {X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data E r} (rd : C →ₛₗ[σ] FDSec X)
  (dict : Formalism.L2.Theta.GA D V → Σ c, ReciprocityTheory.ChartRestriction.G.FD.Frame (X c).Ψ r) (mu : Formalism.L2.Theta.GA D V → ℂ)
end Readings
section Abstract
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G]
end Abstract
section Comparison₂
variable {D : D7} (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j)
variable {LL : Type} [Field LL] [NumberField LL] [Algebra T.Q.c.F LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module T.Q.c.F WL] [IsScalarTower T.Q.c.F LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 T.Q.c.F) WL] [IsScalarTower (𝓞 T.Q.c.F) T.Q.c.F WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G]
end Comparison₂
end GlobalTheory.GoodLat.Road


