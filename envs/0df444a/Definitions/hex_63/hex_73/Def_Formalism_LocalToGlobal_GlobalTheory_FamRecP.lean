-- Prove2me | Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- name    : Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:42.041938+00:00
-- url     : https://prove2.me/theorems/63739705-7383-47cd-8878-14ebff32c6c0
-- title:
--   Fam Rec P
-- statement:
--   Definitions and structural lemmas for Fam Rec P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
section Proj
variable (m : ℕ) (A : Mx D)
end Proj
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
namespace Len
section Gen
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
end Gen
section NF
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
def Good (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] (w : slopeLatticeData.FinPl K) (J : Ideal (𝓞 K)) (c : ℕ) : Prop :=
  J ≠ ⊥ ∧ ∀ Y : Submodule (𝓞 K) V, Y.FG → Submodule.span K (Y : Set V) = ⊤ →
    slopeLatticeData.lenAt w Y (J • Y) = ((finrank K V * c : ℕ) : ℕ∞)
end NF
end Len
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
section Alg
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
end Alg
section Rec
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
def itD (u : D.what₂.Word) : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V :=
  HermitianLatticesTheory.idealSmul ((slopeLatticeData.idealPow (tauZ L) : FractionalIdeal (nonZeroDivisors (𝓞 D.what₂.LL)) D.what₂.LL) :
    Submodule (𝓞 D.what₂.LL) D.what₂.LL) (DV.MramL D u)
end Rec
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
section Sums
variable (m : ℕ) (A : Mx D)
end Sums
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
namespace FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h
theorem nT : A.nT = B.nT := by unfold Data.nT; rw [Fintype.card_congr eT]
theorem sumT (F : ℝ → ℝ) : ∑ t, F (A.aT t) = ∑ t, F (B.aT t) := by
  rw [← Equiv.sum_comp eT]; exact Finset.sum_congr rfl (fun t _ => by rw [h.aT])
theorem fT : A.T = B.T := funext fun u0 => funext (h.T u0)
theorem fh : A.h = B.h := funext fun u0 => funext (h.h u0)
theorem fmuCC : A.muCC = B.muCC := funext h.muCC
theorem fFo : A.Fo = B.Fo := funext h.Fo
theorem logOm : A.logOm = B.logOm := by unfold Data.logOm; rw [h.gam, h.v, h.LpL]
theorem div (C : Consts) (hA : A.DIV C) : B.DIV C := by
  intro u0 u
  have h1 := hA u0 u
  have e := h.sumT (fun y => (m : ℝ) * (ph y - y * B.logOm) - y * Real.log (B.T u0 u))
  rw [h.fmuCC, h.fh, h.fFo, h.logOm, h.fT, h.nT, h.a, h.La, h.B0, h.Nc, h.x, h.ε, e] at h1
  exact h1
end FieldEq
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
section Mod
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
end Mod
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
end Formalism.L2.GlobalTheoryTheory.FamRec
end
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
end Formalism.L2.GlobalTheoryTheory.FamRec
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
end Formalism.L2.GlobalTheoryTheory.FamRec
end


