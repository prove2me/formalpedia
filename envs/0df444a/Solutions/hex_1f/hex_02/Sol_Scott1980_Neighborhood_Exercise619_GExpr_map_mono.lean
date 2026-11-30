-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.GExpr.map_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:50.057016+00:00
-- url     : https://prove2.me/submissions/b80aa992-8f7c-4294-8ca5-eb0ecb6c88fb

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_0b.hex_76.Thm_Scott1980_Neighborhood_Exercise619_oplusMapTok_mono
import Theorems.hex_37.hex_49.Thm_Scott1980_Neighborhood_Exercise619_otimesMapTok_mono
import Theorems.hex_af.hex_66.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_mono
import Theorems.hex_b2.hex_fe.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_mono


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace GExpr
theorem _root_.solution : (T : GExpr) → {X Y : ScottSys} → {f f' : ApproximableMap X.sys Y.sys} →
    f ≤ f' → T.map f ≤ T.map f'
  | .const _, _, _, _, _, _ => le_rfl
  | .var, _, _, _, _, h => h
  | .sum a b, _, _, _, _, h => sumMapTok_mono (solution a h) (solution b h)
  | .prod a b, _, _, _, _, h => prodMapTok_mono (solution a h) (solution b h)
  | .oplus a b, _, _, _, _, h => oplusMapTok_mono (solution a h) (solution b h)
  | .otimes a b, _, _, _, _, h => otimesMapTok_mono (solution a h) (solution b h)
end GExpr
end Scott1980.Neighborhood.Exercise619
