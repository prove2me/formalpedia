-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BwLat.natCast_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:21:14.070795+00:00
-- url     : https://prove2.me/submissions/ca664672-2310-4dd3-ae3a-85e41d677608

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.BwLat
theorem _root_.solution {T : ℕ} (hT : T.Prime) (Q : HeightOneSpectrum (𝓞 E)) (hQ : (T : 𝓞 E) ∈ Q.asIdeal) {s : ℕ}
    (hs : ¬ T ∣ s) : (s : 𝓞 E) ∉ Q.asIdeal := by
  intro h
  have hc : IsCoprime (T : 𝓞 E) (s : 𝓞 E) := ((Nat.Prime.coprime_iff_not_dvd hT).2 hs).cast
  obtain ⟨a, b, e⟩ := hc
  exact one_notMem Q (e ▸ add_mem (Q.asIdeal.mul_mem_left a hQ) (Q.asIdeal.mul_mem_left b h))
end GlobalTheory.Mem.Col2.BwLat
