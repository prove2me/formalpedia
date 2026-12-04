-- Prove2me | solution 1 for GlobalTheory.Pst.IsJumpsAt.count_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:07:36.726023+00:00
-- url     : https://prove2.me/submissions/9e8affab-6dd6-45eb-a471-c322bf9b71eb

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_4b.hex_f0.Thm_GlobalTheory_Pst_IsModel_local_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
variable {Bw} {r : ↥Gw →* GL (Fin m) (Om l)}
variable {L : FinExt l} {r' : ↥Gw →* GL (Fin m) ↥L.1}
namespace GlobalTheory.Pst
namespace IsJumpsAt
theorem _root_.solution (h : IsModel Bw r L r') {τ : E →+* Om l} {τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L.1}
    (hτ : IsInduced Bw τ τ') {J : Multiset ℤ} (hJ : IsJumpsAt P Bw r τ J) (a : ℤ) :
    (J.count a : ℤ) = Bw.multE P L r' τ' a := by
  obtain ⟨_, _, h₁, -, τ₁, t₁, hc⟩ := hJ
  rw [hc, (h₁.local_iff P h).2.2.2 τ τ₁ τ' t₁ hτ]
end IsJumpsAt
end GlobalTheory.Pst
