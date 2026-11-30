-- Prove2me | Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:38:53.632077+00:00
-- url     : https://prove2.me/theorems/2257e08b-2caa-571d-8c2c-f8fe934e98e7
-- title:
--   Block Prod Mem At Self Conj Places
-- statement:
--   Definitions and structural lemmas for Block Prod Mem At Self Conj Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.SelfConjMem
section Block
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)] (X : RowData C V d I J) (F : RF.Flag X)
end Block
section Image
variable {C : Type} [Field C] {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)
variable (r) in

abbrev Var : Type := WVO fun (o : Orb) (_ : Fin 2) => Σ s : ZMod 2, Fin (r (tau o s))
def lt (ρ : Fin N) (w : Var r tau) (col : Fin 2) : Letter Ty r n := ⟨tau w.1 w.2.2.1, w.2.2.2, pl (ρ, col)⟩
def sub (gm : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C) (x : Fin N × Var r tau) : MvPolynomial (Letter Ty r n) C :=
  ∑ col, MvPolynomial.C (gm x.2.1 x.2.2.2.1 col x.2.2.1) * MvPolynomial.X (lt tau pl x.1 x.2 col)
def co (gi : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C) (ℓ : Letter Ty r n) (x : Fin N × Var r tau) : C :=
  ∑ col, if ℓ = lt tau pl x.1 x.2 col then gi x.2.1 x.2.2.2.1 x.2.2.1 col else 0
end Image
def sh (g : Fin 2) : ZMod 2 := if g = 0 then 0 else 1
section One
variable {C : Type} [Field C] {V : VF C} {m : ZMod 2 → ℕ} {J : Fin 2 → Type} [∀ g, Fintype (J g)]
  (X : RowData C V 2 (fun _ => Σ s : ZMod 2, Fin (m s)) J) (F : RF.Flag X)
end One
def cf {C : Type} [Field C] {N n what₂ : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (pr : Fin what₂ → Fin N) (M : Fin 2 → C)
    (ρ : ℕ) (b : Fin n) : C :=
  if h : ρ < what₂ then ∑ col, if b = pl (pr ⟨ρ, h⟩, col) then M col else 0 else 0
section Mem
variable {C : Type} [Field C] {V : VF C} {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (gm : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C)
  {J : Orb → Fin 2 → Type} [∀ o g, Fintype (J o g)]
  (X : ∀ o, RowData C V 2 (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) (J o)) (F : ∀ o, RF.Flag (X o))
end Mem
section Main
variable {C : Type} [Field C] {V : VF C} {Ty : Type} [Fintype Ty] {r : Ty → ℕ} {Orb : Type} [Fintype Orb]
  (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (gm : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C)
  {J : Orb → Fin 2 → Type} [∀ o g, Fintype (J o g)]
  (X : ∀ o, RowData C V 2 (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) (J o)) (F : ∀ o, RF.Flag (X o))
end Main
end GlobalTheory.SelfConjMem


