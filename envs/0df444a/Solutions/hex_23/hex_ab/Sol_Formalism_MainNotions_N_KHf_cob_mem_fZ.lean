-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.cob_mem_fZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:43:24.027211+00:00
-- url     : https://prove2.me/submissions/b98b29c4-7a6a-4305-99c8-752caeda4a55

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_8d.hex_cf.Thm_Formalism_MainNotions_N_KHf_fZ_pos
import Theorems.hex_ef.hex_2a.Thm_Formalism_WeaklyAdmissibleFiltrations_coboundaryMap_mem_finiteCocycles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing (D.nd.O i)) W] [Module (D.nd.O i) W]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) W]
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V) (h : OrbC i dc ρ) (v : V) :
    (fun g => ρ g v - v) ∈ fZ i dc n ρ := by
  by_cases hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)
  · rw [fZ_pos i dc ρ hn]
    exact coboundaryMap_mem_finiteCocycles (PD := Br.PD D.loc D.nbr i _ hn) (h hn) v
  · unfold fZ
    rw [dif_neg hn]
    trivial
end Formalism.MainNotions.N.KHf
